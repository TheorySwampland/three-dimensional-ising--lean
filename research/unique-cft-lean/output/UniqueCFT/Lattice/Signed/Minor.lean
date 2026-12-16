module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a single reference entry to all minors

An entry may be used as a pivot even if it is tiny, provided every
entry is at most a fixed multiple of it. The zero pivot case is included.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

variable {A B : Type*} {δ e D : ℝ}

private theorem abs_four {a b c d L M : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ M)
    (hc : |c| ≤ L) (hd : |d| ≤ M) :
    |a + b - (c + d)| ≤ (L+M) + (L+M) :=
  (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb))
    ((abs_add_le _ _).trans (add_le_add hc hd)))

theorem minor_of_pivot (P : A → B → ℝ) (x : A) (y : B)
    (hδ : 0 ≤ δ) (hm : ∀ i j, |P i j| ≤ 4 * |P x y|)
    (he : ∀ i j, |P i j * P x y - P i y * P x j| ≤ δ) (i k : A) (j l : B) :
    |P i j * P k l - P i l * P k j| ≤ 40 * δ := by
  by_cases hz : P x y = 0
  · have h (u v) : P u v = 0 := abs_nonpos_iff.mp (by simpa [hz] using hm u v)
    simp only [h,mul_zero,sub_self,abs_zero]
    positivity
  let E (u v) := P u v * P x y - P u y * P x v
  have h₁ (a b : A) (c d : B) : |E a c * (P b d * P x y)| ≤ δ * (4 * |P x y| * |P x y|) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (he a c) (mul_le_mul_of_nonneg_right (hm b d) (abs_nonneg _))
      (by positivity) hδ
  have h₂ (a b : A) (c d : B) :
      |E b d * (P a y * P x c)| ≤ δ * (4 * |P x y| * (4 * |P x y|)) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (he b d) (mul_le_mul (hm a y) (hm x c) (abs_nonneg _)
      (by positivity)) (by positivity) hδ
  have hu := abs_four (h₁ i k j l) (h₂ i k j l) (h₁ i k l j) (h₂ i k l j)
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  rw [← abs_of_pos (sq_pos_of_ne_zero hz),← abs_mul]
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · congr 1
    unfold E
    ring
  · rw [abs_of_pos (sq_pos_of_ne_zero hz)]
    ring_nf
    simp only [sq_abs]

/-- Passing from the odd part to the full covariance only costs a
product of the ordinary and even mixing bounds. -/
theorem minor_of_odd (M P : A → B → ℝ)
    (hm : ∀ i j, |M i j| ≤ D) (hp : ∀ i j, |P i j| ≤ D)
    (he : ∀ i j, |M i j - P i j| ≤ e)
    (h : ∀ i k j l, |P i j * P k l - P i l * P k j| ≤ δ)
    (i k : A) (j l : B) :
    |M i j * M k l - M i l * M k j| ≤ δ + 4*e*D := by
  have hu (a b : A) (c d : B) : |M a c * M b d - P a c * P b d| ≤ 2*e*D := by
    have h₁ := mul_le_mul (he a c) (hm b d) (abs_nonneg _) ((abs_nonneg _).trans (he a c))
    have h₂ := mul_le_mul (he b d) (hp a c) (abs_nonneg _) ((abs_nonneg _).trans (he a c))
    rw [show M a c * M b d - P a c * P b d =
      (M a c-P a c)*M b d + (M b d-P b d)*P a c by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [h₁,h₂]
  have ht := (abs_sub _ _).trans (add_le_add (hu i k j l) (hu i k l j))
  rw [show M i j * M k l - M i l * M k j =
    (P i j * P k l - P i l * P k j) +
    ((M i j * M k l - P i j * P k l) - (M i l * M k j - P i l * P k j)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (h i k j l) ht).trans_eq (by ring))

end UniqueCFT.Mixing
end
