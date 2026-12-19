module

public import StressTensor.IsingIII.DoubleCone.Special.Chart

/-! The shifted and dilated test chart identifies the infinitesimal
special transformation with a rescaled translation, including the density term. -/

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

theorem moveTest_differential (Δ : ℝ) (hr : 0 < r) (a : ℝ) (f : RealTest)
    (x v : Point 2) :
    fderiv ℝ (moveTest Δ r a f) (position r a x) (r • v) =
      r ^ (Δ-3) * fderiv ℝ f x v := by
  have hl := through_test (line (position r a x) (r • v)) (x := position r a x)
    (by simp) (moveTest Δ r a f)
  have hd := (through_test (line x v) (x := x) (by simp) f).const_mul (r ^ (Δ-3))
  exact hl.unique (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    dsimp only
    rw [← position_add, moveTest_image Δ hr]))

theorem variation_image (Δ : ℝ) (hr : 0 < r) (a : ℝ) (i : Fin 3) (f : RealTest)
    (hf : HasCompactSupport ⇑f) (x : Point 2) :
    variation Δ i 1 (moveTest Δ r a f) (position r a x) =
      r * moveTest Δ r a (tangent Δ i a f hf) (position r a x) := by
  rw [variation, density_position, field_position, map_smul, smul_eq_mul,
    moveTest_differential Δ hr, moveTest_image Δ hr, moveTest_image Δ hr,
    tangent_apply, variation]
  ring

def push (Δ r a : ℝ) (f : RealTest) : RealTest :=
  magneticPush Δ (moveTest Δ r a f)

theorem push_local (Δ : ℝ) (hr : 0 < r) (hf : Window.Local (region r a) f) :
    Window.Local wedge (push Δ r a f) := magneticPush_local _ (moveTest_local _ hr hf)

theorem push_derivative (Δ : ℝ) (hr : 0 < r) (i : Fin 3)
    (hf : Window.Local (region r a) f) :
    push Δ r a (tangent Δ i a f hf.1) =
      GNS.testDerivative (r⁻¹ • direction i) (push Δ r a f) := by
  have ht := tangent_local Δ i a hf
  apply SchwartzMap.ext
  intro y
  by_cases hy : y ∈ wedge
  · obtain ⟨z,hz,rfl⟩ := g_bijOn.surjOn hy
    obtain ⟨x,rfl⟩ := position_surjective hr a z
    have hs (u : RealTest) (y : Point 2) : GNS.testDerivative (r⁻¹ • direction i) u y =
        r⁻¹ * GNS.testDerivative (direction i) u y := by
      rw [GNS.testDerivative_apply, GNS.testDerivative_apply, map_smul, smul_eq_mul, mul_neg]
    rw [hs, push, push, chart_derivative Δ i (moveTest_local Δ hr hf) hz,
      variation_image Δ hr a i f hf.1 x, magneticPush_apply Δ (moveTest_local Δ hr ht) hz]
    field_simp
  have hs : y ∉ tsupport ⇑(push Δ r a f) := fun h => hy ((push_local Δ hr hf).2 h)
  rw [(push_local Δ hr ht).eq_zero hy, GNS.testDerivative_apply, fderiv_zero hs,
    zero_apply, neg_zero]

#check @moveTest_differential
#print axioms moveTest_differential
#check @variation_image
#print axioms variation_image
#check @push_local
#print axioms push_local
#check @push_derivative
#print axioms push_derivative

end StressTensor.IsingIII.DoubleCone.Special
end
