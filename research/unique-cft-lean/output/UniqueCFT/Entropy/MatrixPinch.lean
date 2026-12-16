module

public import UniqueCFT.Entropy.MatrixMixed
import Mathlib.Tactic.Positivity

/-!
# Tests respecting the classical record

Pinching a matrix in the measured coordinates is a trace-symmetric
conditional expectation. It is contractive in the operator norm. These
facts let one transfer the variational tests on the unmeasured states
to the two partially measured endpoints.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Matrix.Norms.L2Operator

variable {U A L : Type*} [DecidableEq L] (e : U ≃ A × L)

@[simp] theorem readOn_idem (X : Matrix U U ℝ) : readOn e (readOn e X) = readOn e X := by
  ext i j
  by_cases h : (e i).2 = (e j).2 <;> simp [readOn_apply, h]

theorem readOn_transpose (X : Matrix U U ℝ) : readOn e Xᵀ = (readOn e X)ᵀ := by
  ext i j
  rw [readOn_apply, Matrix.transpose_apply, Matrix.transpose_apply, readOn_apply]
  exact if_congr eq_comm rfl rfl

variable [Fintype U]

theorem readOn_mul_left (X Y : Matrix U U ℝ) :
    readOn e (readOn e X * Y) = readOn e X * readOn e Y := by
  ext i j
  rw [readOn_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : (e i).2 = (e j).2
  · rw [ite_eq_left hij]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : (e i).2 = (e k).2
    · rw [readOn_apply e Y, ite_eq_left (h.symm.trans hij)]
    · simp [readOn_apply, h]
  rw [ite_eq_right hij]
  symm
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : (e i).2 = (e k).2
  · have hh : (e k).2 ≠ (e j).2 := fun h' => hij (h.trans h')
    simp [readOn_apply, hh]
  · simp [readOn_apply, h]

theorem readOn_mul_right (X Y : Matrix U U ℝ) :
    readOn e (X * readOn e Y) = readOn e X * readOn e Y := by
  apply Matrix.transpose_injective
  rw [← readOn_transpose, transpose_mul, ← readOn_transpose, readOn_mul_left, transpose_mul,
    readOn_transpose, readOn_transpose]

theorem trace_readOn_mul (P X : Matrix U U ℝ) :
    (readOn e P * X).trace = (P * readOn e X).trace := by
  rw [← trace_readOn e (readOn e P * X), readOn_mul_left,
    ← readOn_mul_right e P X, trace_readOn]

variable [DecidableEq U] [Fintype L]

/-- Each input slice contributes to only the matching output slice. -/
theorem norm_readOn_le (X : Matrix U U ℝ) : ‖readOn e X‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    mul_pow, EuclideanSpace.real_norm_sq_eq]
  let u (k : L) (i : U) := if k = (e i).2 then v i else 0
  have he (i : U) : (readOn e X *ᵥ ⇑v) i = (X *ᵥ u (e i).2) i := by
    simp only [Matrix.mulVec, dotProduct, readOn_apply, u, ite_mul, mul_ite, zero_mul, mul_zero]
  have hu : ∑ k : L, ∑ i, u k i ^ 2 = ∑ i, v i ^ 2 := by
    rw [Finset.sum_comm]
    simp [u, ite_pow]
  calc
    ∑ i, (readOn e X *ᵥ ⇑v) i ^ 2 ≤ ∑ k : L, ∑ i, (X *ᵥ u k) i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [he]
      exact Finset.single_le_sum (f := fun k => (X *ᵥ u k) i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    _ ≤ ∑ k : L, ‖X‖ ^ 2 * ∑ i, u k i ^ 2 :=
      Finset.sum_le_sum fun _ _ => sq_mulVec_le _ _
    _ = _ := by rw [← Finset.mul_sum, hu]

end UniqueCFT.Entropy.Mutual
end
