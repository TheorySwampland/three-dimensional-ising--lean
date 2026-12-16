module

public import UniqueCFT.Entropy.Transfer.Partition
import Mathlib.Tactic.Ring

/-!
# Joint mean-square error of the likelihood ratio

Applying the one-sided result in each order controls the full two-variable
density by finite observation labels on both sides. The contraction keeps
the estimate independent of the number of labels.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

variable {A B P Q : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]

def jointError (T : A → B → ℝ) (π : A → P) (σ : B → Q) : ℝ :=
  ∑ b, col T b * ∑ a, row T a *
    (density T a b - density (coarse T π σ) (π a) (σ b)) ^ 2

variable {T : A → B → ℝ} {π : A → P} {σ : B → Q}

lemma jointError_nonneg (hp : ∀ a b, 0 ≤ T a b) :
    0 ≤ jointError T π σ :=
  Finset.sum_nonneg fun b _ => mul_nonneg (col_nonneg hp b)
    (Finset.sum_nonneg fun a _ => mul_nonneg (row_nonneg hp a) (sq_nonneg _))

private theorem fixed_column (hp : ∀ a b, 0 ≤ T a b) (π : A → P) (σ : B → Q) (b : B) :
    (∑ a, row T a * (density T a b - density (coarse T π σ) (π a) (σ b)) ^ 2) ≤
      columnError (row T) π (fun a => density T a b) +
      ∑ a, row T a * (density T a b - mean (col T) σ (density T a) (σ b)) ^ 2 := by
  simp_rw [density_coarse π σ hp]
  rw [error_decomposition (row T) π (fun a => density T a b) (row_nonneg hp)
    (mean (row T) π (fun a => mean (col T) σ (density T a) (σ b)))]
  exact add_le_add le_rfl (mean_contract _ _ _ _ (row_nonneg hp))

theorem jointError_le_sum (hp : ∀ a b, 0 ≤ T a b) (π : A → P) (σ : B → Q) :
    jointError T π σ ≤
      (∑ b, col T b * columnError (row T) π (fun a => density T a b)) +
      ∑ a, row T a * columnError (col T) σ (density T a) := by
  unfold jointError
  refine (Finset.sum_le_sum (fun b _ =>
    mul_le_mul_of_nonneg_left (fixed_column hp π σ b) (col_nonneg hp b))).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add le_rfl (le_of_eq ?_)
  simp only [columnError, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem jointError_le {ε₁ ε₂ : ℝ} (hp : ∀ a b, 0 ≤ T a b)
    (h1 : (∑ a, ∑ b, T a b) = 1)
    (hl : ∀ b, columnError (row T) π (fun a => density T a b) ≤ ε₁)
    (hr : ∀ a, columnError (row (transpose T)) σ
      (fun b => density (transpose T) b a) ≤ ε₂) :
    jointError T π σ ≤ ε₁ + ε₂ := by
  simp_rw [density_transpose] at hr
  apply (jointError_le_sum hp π σ).trans
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hl b)
      (col_nonneg hp b)).trans ?_
    simp only [← Finset.sum_mul, col]
    rw [Finset.sum_comm, h1, one_mul]
  · refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr a)
      (row_nonneg hp a)).trans ?_
    simp only [← Finset.sum_mul, row, h1, one_mul, le_refl]

end UniqueCFT.Entropy.Transfer
end
