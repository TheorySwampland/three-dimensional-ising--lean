module

public import StressTensor.IsingIII.Covariance.Moment

/-! Rewrite the cross moment as a sum over the first lattice site and
the displacement of the second. The support in the first variable is
fixed by the first test, independently of the displacement. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {H G : Point 2 → Tensor} {a : ℝ} {x : Site}

/-- At the anchor site the first test is fixed. The second test is
evaluated at the physical point of the translated site. -/
def shiftedRow (ν : CriticalState) (ℓ : ℝ × ℝ) (H G : Point 2 → Tensor) (a : ℝ) (x : Site) : ℝ :=
  ∑' d : Site, latticeCovariance ν ℓ (H (latticePoint a x)) (G (latticePoint a (d + x))) d

theorem shiftedRow_zero (hx : H (latticePoint a x) = 0) :
    shiftedRow ν ℓ H G a x = 0 := by
  simp [shiftedRow, hx, latticeCovariance, contract]

theorem shiftedRow_eq_sum (ν : CriticalState) (ℓ : ℝ × ℝ) (H : Point 2 → Tensor)
    {S : Finset Site} (hS : ∀ y ∉ S, G (latticePoint a y) = 0) (x : Site) :
    shiftedRow ν ℓ H G a x = ∑ y ∈ S, latticeCovariance ν ℓ (H (latticePoint a x))
      (G (latticePoint a y)) (y - x) := by
  rw [shiftedRow, ← (Equiv.subRight x).tsum_eq]
  simp only [show ∀ y : Site, Equiv.subRight x y = y - x from fun _ => rfl, sub_add_cancel]
  exact tsum_eq_sum fun y hy => by simp [hS y hy, latticeCovariance, contract]

theorem integrable_cross (ν : CriticalState) (ℓ : ℝ × ℝ) (ha : 0 < a)
    (hH : IsTensorTest H) (hG : IsTensorTest G) :
    Integrable (fun σ => stressSum ℓ H a σ * stressSum ℓ G a σ) ν.val.toMeasure :=
  ((continuous_stressSum ℓ ha hH).mul (continuous_stressSum ℓ ha hG)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- The normalized cross moment is exactly the lattice Riemann sum of
the translated rows. Both reductions to finite sums precede integration. -/
theorem cross_moment_eq (ν : CriticalState) (ℓ : ℝ × ℝ) (ha : 0 < a)
    (hH : IsTensorTest H) (hG : IsTensorTest G) :
    a ^ 3 * (∫ σ, stressSum ℓ H a σ * stressSum ℓ G a σ ∂ν.val.toMeasure) =
      ∑' x : Site, a ^ 3 * shiftedRow ν ℓ H G a x := by
  obtain ⟨S, hS⟩ := Agreement.finite_tensor ha hH
  obtain ⟨U, hU⟩ := Agreement.finite_tensor ha hG
  have hi (x y : Site) : Integrable (fun σ =>
      contract (latticeTensor ℓ σ x) (H (latticePoint a x)) *
      contract (latticeTensor ℓ σ y) (G (latticePoint a y))) ν.val.toMeasure := by
    simp only [contract_comm (latticeTensor _ _ _)]
    exact ((continuous_contract ℓ x _).mul (continuous_contract ℓ y _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [tsum_eq_sum (s := S) (fun x hx => by rw [shiftedRow_zero (hS x hx), mul_zero])]
  simp only [stressSum_eq_sum ℓ hS, stressSum_eq_sum ℓ hU, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => congrArg (a ^ 3 * ·) ?_
  rw [integral_finsetSum _ fun y _ => hi x y, shiftedRow_eq_sum ν ℓ H hU]
  exact Finset.sum_congr rfl fun y _ => covariance_translate ν ℓ x y _ _

end StressTensor.IsingIII.Covariance
end
