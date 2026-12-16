module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing logarithms of two finite averages by coupling

A difference estimate relative to every reference value can be integrated
against the second marginal. This avoids a pointwise lower bound on the
test, which may be a rare endpoint event.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

variable {A : Type*} [Fintype A]

/-- A finite nonnegative coupling, specified by its two marginal weights. -/
structure TableCoupling (p q : A → ℝ) (π : A → A → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ π x y
  left : ∀ x, ∑ y, π x y = p x
  right : ∀ y, ∑ x, π x y = q y

namespace TableCoupling

variable {p q : A → ℝ} {π : A → A → ℝ}

theorem transpose (h : TableCoupling p q π) : TableCoupling q p (fun y x => π x y) :=
  ⟨fun y x => h.nonneg x y, h.right, h.left⟩

theorem left_nonneg (h : TableCoupling p q π) (x : A) : 0 ≤ p x :=
  (Finset.sum_nonneg fun y _ => h.nonneg x y).trans_eq (h.left x)

theorem right_nonneg (h : TableCoupling p q π) (y : A) : 0 ≤ q y :=
  h.transpose.left_nonneg y

theorem mean_sub (h : TableCoupling p q π) (F : A → ℝ) :
    (∑ x, p x * F x) - (∑ y, q y * F y) =
      ∑ x, ∑ y, π x y * (F x - F y) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [← Finset.sum_mul, h.left]
  · rw [Finset.sum_comm (f := fun x y => π x y * F y)]
    simp only [← Finset.sum_mul, h.right]

/-- A coupling estimate for a log ratio. The second marginal alone must
have mass one. -/
theorem log_mean_le (h : TableCoupling p q π) (hq : ∑ y, q y = 1)
    {F : A → ℝ} {d : A → A → ℝ}
    (hpF : 0 < ∑ x, p x * F x) (hqF : 0 < ∑ y, q y * F y)
    (hf : ∀ x y z, F x - F y ≤ d x y * F z) :
    Real.log (∑ x, p x * F x) - Real.log (∑ y, q y * F y) ≤ ∑ x, ∑ y, π x y * d x y := by
  have hrel (x y : A) : F x - F y ≤ d x y * ∑ z, q z * F z := by
    calc
      _ = ∑ z, q z * (F x - F y) := by rw [← Finset.sum_mul, hq, one_mul]
      _ ≤ ∑ z, d x y * (q z * F z) := by
        apply Finset.sum_le_sum
        intro z _
        rw [mul_left_comm (d x y)]
        exact mul_le_mul_of_nonneg_left (hf x y z) (h.right_nonneg z)
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [← Real.log_div hpF.ne' hqF.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hpF hqF)).trans ?_
  rw [div_sub_one hqF.ne', div_le_iff₀ hqF, h.mean_sub F]
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hrel x y) (h.nonneg x y)

/-- Two tests on opposite ends of the odds ratio pay the same coupled
discrepancy once in each direction. -/
theorem log_odds_le (h : TableCoupling p q π) (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    {F G : A → ℝ} {d : A → A → ℝ}
    (hpF : 0 < ∑ x, p x * F x) (hqF : 0 < ∑ y, q y * F y)
    (hpG : 0 < ∑ x, p x * G x) (hqG : 0 < ∑ y, q y * G y)
    (hf : ∀ x y z, F x - F y ≤ d x y * F z)
    (hg : ∀ x y z, G y - G x ≤ d x y * G z) :
    Real.log (∑ x, p x * F x) + Real.log (∑ y, q y * G y) -
      Real.log (∑ x, p x * G x) - Real.log (∑ y, q y * F y) ≤
      2 * ∑ x, ∑ y, π x y * d x y := by
  have h₁ := h.log_mean_le hq hpF hqF hf
  have h₂ := h.transpose.log_mean_le hp (d := fun y x => d x y) hqG hpG
    (fun y x z => hg x y z)
  rw [Finset.sum_comm] at h₂
  linarith only [h₁, h₂]

end TableCoupling
end UniqueCFT.Mixing
end
