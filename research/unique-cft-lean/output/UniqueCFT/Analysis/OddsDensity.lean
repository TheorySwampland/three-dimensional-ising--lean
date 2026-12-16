module

public import UniqueCFT.Analysis.Odds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison with the actual marginals

Summing the two orders of a cross-ratio inequality over the opposite
corner compares an entry to its product-law prediction. There is no loss
in the constant. Zero rows and columns remain allowed.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing.CrossRatioBound

variable {A B : Type*} [Fintype A] [Fintype B] {P : A → B → ℝ} {C : ℝ}

lemma entry_upper (h : CrossRatioBound P C) (a : A) (b : B) :
    P a b * (∑ x, ∑ y, P x y) ≤ C * ((∑ y, P a y) * ∑ x, P x b) := by
  rw [mul_comm (∑ y, P a y), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [mul_comm (P x b)]
  exact h a x b y

lemma entry_lower (h : CrossRatioBound P C) (a : A) (b : B) :
    (∑ y, P a y) * (∑ x, P x b) ≤ C * (P a b * ∑ x, ∑ y, P x y) := by
  rw [mul_comm (∑ y, P a y), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [mul_comm (P x b)]
  exact h a x y b

private lemma abs_gap {x y : ℝ} (hc : 1 ≤ C) (hy : 0 ≤ y)
    (hu : x ≤ C * y) (hl : y ≤ C * x) :
    |x - y| ≤ (C - 1) * y := by
  rw [abs_le]
  constructor
  · rcases le_total x y with hxy | hyx
    · have h := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hc)
      linarith only [hl, h]
    · exact (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hc) hy)).trans (sub_nonneg.mpr hyx)
  · linarith only [hu]

/-- The density estimate in a form valid even for null entries. -/
lemma entry_error (h : CrossRatioBound P C) (hP : ∀ a b, 0 ≤ P a b)
    (hc : 1 ≤ C) (a : A) (b : B) :
    |P a b * (∑ x, ∑ y, P x y) - (∑ y, P a y) * (∑ x, P x b)| ≤
      (C - 1) * ((∑ y, P a y) * (∑ x, P x b)) :=
  abs_gap hc (mul_nonneg (Finset.sum_nonneg fun _ _ => hP _ _)
    (Finset.sum_nonneg fun _ _ => hP _ _)) (h.entry_upper a b) (h.entry_lower a b)

/-- Density relative to the product of the normalized marginals. -/
lemma density_error (h : CrossRatioBound P C) (hP : ∀ a b, 0 ≤ P a b)
    (hc : 1 ≤ C) {a : A} {b : B} (ha : 0 < ∑ y, P a y) (hb : 0 < ∑ x, P x b) :
    |P a b * (∑ x, ∑ y, P x y) / ((∑ y, P a y) * ∑ x, P x b) - 1| ≤ C - 1 := by
  have hp := mul_pos ha hb
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact h.entry_error hP hc a b

end UniqueCFT.Mixing.CrossRatioBound

end
