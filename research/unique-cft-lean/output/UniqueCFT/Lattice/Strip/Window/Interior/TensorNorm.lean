module

public import UniqueCFT.Lattice.Strip.Window.Alignment
import Mathlib.Tactic.Positivity

/-! The operator norm of the real tensor trial is controlled uniformly
in both alphabet sizes. Apply the one-factor estimates successively
to the columns and to the rows of a coefficient array. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem sum_square_bound (X : Matrix I I ℝ) (f : I → ℝ) :
    ∑ i, (∑ j, X i j * f j)^2 ≤ ‖X‖^2 * ∑ j, (f j)^2 := by
  let A := toEuclideanCLM (n := I) (𝕜 := ℝ) X
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 f
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    show ‖A‖ = ‖X‖ from l2_opNorm_toEuclideanCLM X] at h
  exact h

theorem tensor_bound (X : Matrix I I ℝ) (Y : Matrix J J ℝ) (f : I × J → ℝ) :
    ∑ z, ((X ⊗ₖ Y) *ᵥ f) z ^ 2 ≤ (‖X‖ * ‖Y‖)^2 * ∑ z, f z ^ 2 := by
  let a := fun (k : I) (j : J) => ∑ l, Y j l * f (k,l)
  have he (i : I) (j : J) : ((X ⊗ₖ Y) *ᵥ f) (i,j) = ∑ k, X i k * a k j := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, mul_assoc,
      a, Finset.mul_sum]
  simp only [Fintype.sum_prod_type, he, mul_pow]
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum fun j _ => sum_square_bound X (fun k => a k j))
  rw [← Finset.mul_sum, mul_assoc, Finset.sum_comm (f := fun j k => a k j ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => sum_square_bound Y (fun l => f (k,l))

theorem norm_tensor_le (X : Matrix I I ℝ) (Y : Matrix J J ℝ) :
    ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact tensor_bound X Y v

end UniqueCFT.StripWindow.Interior
end
