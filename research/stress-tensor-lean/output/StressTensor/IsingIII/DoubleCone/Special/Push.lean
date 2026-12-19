module

public import StressTensor.IsingIII.DoubleCone.Special.Direction

/-! Differentiate the physical change of magnetic tests on the local
chart. The exterior equality uses the closed supports on the two sides. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

theorem through_test {p : ℝ → Point 2} {v : Point 2} (hp : HasDerivAt p v 0)
    (hx : p 0 = x) (f : RealTest) :
    HasDerivAt (fun t => f (p t)) (fderiv ℝ f x v) 0 := by
  subst x
  exact (f.differentiable _).hasFDerivAt.comp_hasDerivAt 0 hp

theorem chart_line (i : Fin 3) (hx : x ∈ cone) :
    HasDerivAt (fun t : ℝ => g (x + t • field i 1 x)) (direction i) 0 := by
  have hd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • field i 1 x) := by
    rw [zero_smul, add_zero]
    exact ((deriv_g (d_pos hx)).differentiableAt).hasFDerivAt
  rw [← direction_image i hx]
  exact hd.comp_hasDerivAt 0 (line x _)

theorem chart_derivative (Δ : ℝ) (i : Fin 3) (hf : Window.Local cone f) (hx : x ∈ cone) :
    GNS.testDerivative (direction i) (magneticPush Δ f) (g x) =
      scale x ^ (Δ-3) * variation Δ i 1 f x := by
  have hl := through_test (chart_line i hx) (x := g x) (by simp) (magneticPush Δ f)
  have hr := (scale_power_tangent i hx (Δ-3)).fun_mul
    (through_test (line x (field i 1 x)) (x := x) (by simp) f)
  have he : (fun t : ℝ => magneticPush Δ f (g (x + t • field i 1 x))) =ᶠ[𝓝 0]
      (fun t : ℝ => scale (x + t • field i 1 x) ^ (Δ-3) * f (x + t • field i 1 x)) := by
    have hm := (line x (field i 1 x)).continuousAt.eventually
      (isOpen_cone.mem_nhds (by simpa using hx))
    exact hm.mono fun _ h => magneticPush_apply Δ hf h
  rw [GNS.testDerivative_apply, hl.unique (hr.congr_of_eventuallyEq he), variation,
    zero_smul, add_zero]
  ring

theorem push_tangent (Δ : ℝ) (i : Fin 3) (hf : Window.Local cone f) :
    magneticPush Δ (tangent Δ i 1 f hf.1) = GNS.testDerivative (direction i) (magneticPush Δ f) := by
  have ht := tangent_local Δ i 1 hf
  apply SchwartzMap.ext
  intro y
  by_cases hy : y ∈ wedge
  · obtain ⟨x,hx,rfl⟩ := (g_bijOn.surjOn hy)
    rw [chart_derivative Δ i hf hx, magneticPush_apply Δ ht hx, tangent_apply]
  have hs : y ∉ tsupport ⇑(magneticPush Δ f) := fun h => hy ((magneticPush_local Δ hf).2 h)
  rw [(magneticPush_local Δ ht).eq_zero hy, GNS.testDerivative_apply, fderiv_zero hs,
    zero_apply, neg_zero]

#check @through_test
#print axioms through_test
#check @chart_line
#print axioms chart_line
#check @chart_derivative
#print axioms chart_derivative
#check @push_tangent
#print axioms push_tangent

end StressTensor.IsingIII.DoubleCone.Special
end
