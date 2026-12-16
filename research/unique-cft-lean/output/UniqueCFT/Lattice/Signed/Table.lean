module

public import UniqueCFT.Lattice.Signed.Composition
public import UniqueCFT.Entropy.Transfer.Table
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Second minors of finite Markov tables, normalized by the four
endpoint masses. The separator may have arbitrarily many atoms, and
its smallest mass does not enter the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Transfer

variable {A B H : Type*} [Fintype A] [Fintype B] [Fintype H]
    {T : A → B → ℝ} {J : A → H → ℝ} {Q : H → B → ℝ}

/-- Covariance of two point indicators under the table. -/
def centeredEntry (T : A → B → ℝ) (a : A) (b : B) : ℝ :=
  T a b - row T a * col T b

def MinorBound (T : A → B → ℝ) (K : ℝ) : Prop :=
  ∀ a a' b b', |centeredEntry T a b * centeredEntry T a' b' -
    centeredEntry T a b' * centeredEntry T a' b| ≤ K * row T a * row T a' * col T b * col T b'

namespace Markov

variable (h : Markov T J Q) (hp : ∀ i, 0 < row Q i)
    (hm : ∀ i, col J i = row Q i) (ht : ∑ i, row Q i = 1)

include h hp

omit [Fintype A] in
theorem left_marginal (a : A) : row T a = row J a := by
  have e b := h a b
  simp only [row, e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ (hp i).ne'

include hm

theorem right_marginal (b : B) : col T b = col Q b := by
  have e a := h a b
  simp only [col, e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_div, ← Finset.sum_mul]
  change col J i * Q i b / row Q i = Q i b
  rw [hm, mul_comm]
  exact mul_div_cancel_right₀ _ (hp i).ne'

include ht

theorem centered_through (a : A) (b : B) :
    centeredEntry T a b =
      ∑ i, centeredEntry J a i * centeredEntry Q i b / row Q i := by
  have he (i : H) : centeredEntry J a i * centeredEntry Q i b / row Q i =
      J a i * Q i b / row Q i - (J a i * col Q b) - (row J a * Q i b) +
        (row J a * col Q b) * row Q i := by
    rw [centeredEntry, centeredEntry, hm]
    have hp' := hp i
    field_simp
    ring
  rw [centeredEntry, h.left_marginal hp, h.right_marginal hp hm, h a b]
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ht]
  rw [show ∑ i, J a i = row J a from rfl, show ∑ i, Q i b = col Q b from rfl]
  ring

theorem minor_bound {K L : ℝ} (hk : 0 ≤ K) (ha : ∀ a, 0 ≤ row J a)
    (hJ : MinorBound J K) (hQ : MinorBound Q L) : MinorBound T (K * L / 2) := by
  intro a a' b b'
  have h₁ i j : |centeredEntry J a i * centeredEntry J a' j -
      centeredEntry J a j * centeredEntry J a' i| ≤
      K * row J a * row J a' * row Q i * row Q j := by
    simpa only [hm] using hJ a a' i j
  have h₂ i j : |centeredEntry Q i b * centeredEntry Q j b' -
      centeredEntry Q j b * centeredEntry Q i b'| ≤
      L * col Q b * col Q b' * row Q i * row Q j := by
    rw [mul_comm (centeredEntry Q j b) (centeredEntry Q i b')]
    exact (hQ i j b b').trans_eq (by ring)
  simp only [h.centered_through hp hm ht, h.left_marginal hp, h.right_marginal hp hm]
  exact (Mixing.minor_composition hp ht (mul_nonneg (mul_nonneg hk (ha a)) (ha a'))
    (centeredEntry J a) (centeredEntry J a') (fun i => centeredEntry Q i b)
    (fun i => centeredEntry Q i b') h₁ h₂).trans_eq (by ring)

end Markov
end UniqueCFT.Entropy.Transfer
end
