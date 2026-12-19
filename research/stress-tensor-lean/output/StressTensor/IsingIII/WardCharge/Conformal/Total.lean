module

public import StressTensor.IsingIII.WardCharge.Conformal.Base
import StressTensor.IsingIII.WardCharge.Conformal.Curve.Main
import StressTensor.IsingIII.WardCharge.Conformal.Global.Main
import StressTensor.IsingIII.WardCharge.Conformal.PairLimit
import StressTensor.IsingIII.WardCharge.Conformal.Polarization

/-! The total conformal charge is zero. In the magnetic sector the
claim is infinitesimal covariance. Replacing a stress by an enclosed
magnetic pair propagates this equality to every mixed background. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C c : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {k m : ℕ}
    {x : Config 2 k} {y : Config 2 m} {χ : RealTest}

/-- A compact cutoff equal to one near every insertion has zero charge.
The same cutoff works before and after each magnetic pair limit. -/
theorem total_zero (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0)
    (hs : IsSeparated x y) (hχ : HasCompactSupport (χ : Point 2 → ℝ))
    (hx : ∀ i, (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 1)
    (hy : ∀ j, (χ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] fun _ => 1)
    (A : Fin k → Tensor) (g : Generator) : charge T.kernel x y A g χ = 0 := by
  induction k generalizing m with
  | zero =>
    rw [magnetic_localWard hT x y hs A g χ hχ (fun i => ⟨1, hx i⟩) (fun j => ⟨1, hy j⟩),
      localAction_global Δ T.kernel A g (fun i => (hx i).eq_of_nhds)
        (fun j => (hy j).eq_of_nhds)]
    exact globalAction_zero hT.smooth hs (has_orbit hT.primary hs A g)
  | succ k ih =>
    obtain ⟨q,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨B,A,rfl⟩ := Fin.exists_cons A
    have hx' : ConstantNear χ (Fin.cons q x) := fun i => ⟨1, hx i⟩
    have hy' : ConstantNear χ y := fun j => ⟨1, hy j⟩
    have hw := separated_window hs hx' hy' g
    refine integral_of_shear hT.symmetricTraceless hw
      (fun _ => integrand_integrable hT.smooth (window_test g hχ) hw _)
      (0 : Tensor →ₗ[ℝ] ℝ) (fun _ => rfl) rfl ?_ B
    intro e f he hf
    have hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 1 := hx 0
    have hz (v : Point 2) (hv : radius v = 1) :
        ∀ᶠ r : ℝ in 𝓝[>] 0, chargePair Δ T.kernel x y A g χ q v r = 0 := by
      filter_upwards [separated_ends hs hv, near_ends hq v] with r hr hends
      have hnew (i : Fin (m+2)) :
          (χ : Point 2 → ℝ) =ᶠ[𝓝 (ends y q v r i)] fun _ => 1 := by
        cases i using Fin.cases with
        | zero => exact hends.1
        | succ i =>
          cases i using Fin.cases with
          | zero => exact hends.2
          | succ i => exact hy i
      rw [chargePair, ih hr (fun i => hx i.succ) hnew A, mul_zero]
    have ht := (tendsto_chargePair hU hT.separatedLimit hT.smooth hχ hs hx' hy' g A he hf).comp
      (tendsto_id.prodMk tendsto_const_nhds)
    have heq : c * charge T.kernel (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ = 0 := by
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
      filter_upwards [hz e he, hz f hf] with r h₁ h₂
      simp only [Function.comp_apply, id_eq, h₁, h₂, sub_zero, zero_div]
    exact (mul_eq_zero.mp heq).resolve_left hc

end StressTensor.IsingIII.WardCharge.Conformal
end
