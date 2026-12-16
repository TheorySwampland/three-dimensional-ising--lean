module

public import UniqueCFT.Analysis.OddsDensity
import Mathlib.Tactic.Ring

/-!
# Relative first-moment mixing from a cross-ratio bound

The covariance estimate uses the first absolute moment of each test under
its actual marginal. A pointwise conditional estimate follows by taking a
singleton test in the second block.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing.CrossRatioBound

variable {A B : Type*} [Fintype A] [Fintype B] {P : A → B → ℝ} {C : ℝ}

lemma covariance_raw (h : CrossRatioBound P C) (hP : ∀ a b, 0 ≤ P a b)
    (hc : 1 ≤ C) (f : A → ℝ) (g : B → ℝ) :
    |(∑ a, ∑ b, P a b * (f a * g b)) * (∑ a, ∑ b, P a b) -
      (∑ a, (∑ b, P a b) * f a) * (∑ b, (∑ a, P a b) * g b)| ≤
      (C - 1) * ((∑ a, (∑ b, P a b) * |f a|) * ∑ b, (∑ a, P a b) * |g b|) := by
  rw [Finset.sum_mul, Finset.sum_mul_sum (f := fun a => (∑ b, P a b) * f a),
    Finset.sum_mul_sum (f := fun a => (∑ b, P a b) * |f a|),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have he := mul_le_mul_of_nonneg_right (h.entry_error hP hc a b)
    (abs_nonneg (f a * g b))
  rw [← abs_mul, abs_mul (f a) (g b)] at he
  convert he using 1
  · congr 1
    ring
  · ring

lemma covariance (h : CrossRatioBound P C) (hP : ∀ a b, 0 ≤ P a b)
    (hc : 1 ≤ C) (f : A → ℝ) (g : B → ℝ) :
    |(∑ a, ∑ b, P a b * (f a * g b)) / (∑ a, ∑ b, P a b) -
      ((∑ a, (∑ b, P a b) * f a) / (∑ a, ∑ b, P a b)) *
      ((∑ b, (∑ a, P a b) * g b) / (∑ a, ∑ b, P a b))| ≤
      (C - 1) * ((∑ a, (∑ b, P a b) * |f a|) / (∑ a, ∑ b, P a b)) *
        ((∑ b, (∑ a, P a b) * |g b|) / (∑ a, ∑ b, P a b)) := by
  let Z := ∑ a, ∑ b, P a b
  by_cases hz : Z = 0
  · simp [show (∑ a, ∑ b, P a b) = 0 from hz]
  have he := div_le_div_of_nonneg_right (h.covariance_raw hP hc f g)
    (sq_nonneg Z)
  rw [← abs_of_nonneg (sq_nonneg Z)] at he
  rw [← abs_div, abs_of_nonneg (sq_nonneg Z), sq] at he
  rw [mul_assoc (C - 1), div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  rw [← mul_div_mul_right (∑ a, ∑ b, P a b * (f a * g b)) Z hz, ← sub_div]
  simpa only [Z, mul_assoc] using he

lemma conditional_gap (h : CrossRatioBound P C) (hP : ∀ a b, 0 ≤ P a b)
    (hc : 1 ≤ C) (f : A → ℝ) {b : B} (hb : 0 < ∑ a, P a b)
    (hz : 0 < ∑ a, ∑ y, P a y) :
    |(∑ a, P a b * f a) / (∑ a, P a b) -
      (∑ a, (∑ y, P a y) * f a) / (∑ a, ∑ y, P a y)| ≤
      (C - 1) * ((∑ a, (∑ y, P a y) * |f a|) / (∑ a, ∑ y, P a y)) := by
  classical
  have he := h.covariance_raw hP hc f (fun y => if y = b then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    apply_ite abs, abs_one, abs_zero] at he
  rw [div_sub_div _ _ hb.ne' hz.ne', abs_div, abs_of_pos (mul_pos hb hz),
    div_le_iff₀ (mul_pos hb hz)]
  rw [mul_comm (∑ a, P a b)]
  refine he.trans_eq ?_
  rw [mul_assoc (C - 1), ← mul_assoc (_ / _) (∑ a, P a b),
    mul_right_comm (_ / _) (∑ a, P a b), div_mul_cancel₀ _ hz.ne']

end UniqueCFT.Mixing.CrossRatioBound

end
