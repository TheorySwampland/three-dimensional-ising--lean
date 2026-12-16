module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean-square comparison from a lower product bound

A finite joint law dominating its product of marginals controls the
variance in one coordinate by the error of comparison with any function
of the other coordinate. We allow zero fibers and arbitrary total mass.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The weighted mean minimizes squared error against a constant. -/
lemma mean_square_min (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x) {m : ℝ}
    (hm : (∑ x, p x) = m) (hm' : 0 < m) (z : ℝ) :
    let b := (∑ x, p x * f x) / m
    (∑ x, p x * (f x - b) ^ 2) ≤ ∑ x, p x * (f x - z) ^ 2 := by
  intro b
  have hmean : (∑ x, p x * (f x - b)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, b,
      mul_div_cancel₀ _ hm'.ne', sub_self]
  have hsum :
      (∑ x, p x * (f x - z) ^ 2) =
      (∑ x, p x * (f x - b) ^ 2) +
        2 * (b - z) * (∑ x, p x * (f x - b)) + ∑ x, p x * (b - z) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum, hmean, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _))

/-- The factor C is the reciprocal of the lower density bound. The
conditional mean in the conclusion is fixed independently of the second
test, and may be taken as zero when the entire table vanishes. -/
theorem doeblin_variance (P : X → Y → ℝ) (hp : ∀ x y, 0 ≤ P x y)
    {C : ℝ} (hl : ∀ x y, (∑ z, P x z) * (∑ u, P u y) ≤
      C * P x y * (∑ u, ∑ z, P u z)) (f : X → ℝ) (g : Y → ℝ) :
    let m := ∑ x, ∑ y, P x y
    let b := (∑ x, (∑ y, P x y) * f x) / m
    (∑ x, ∑ y, P x y * (f x - b) ^ 2) ≤
      C * ∑ x, ∑ y, P x y * (f x - g y) ^ 2 := by
  intro m b
  let p := fun x => ∑ y, P x y
  let q := fun y => ∑ x, P x y
  have hpx (x : X) : 0 ≤ p x := Finset.sum_nonneg fun _ _ => hp _ _
  have hqy (y : Y) : 0 ≤ q y := Finset.sum_nonneg fun _ _ => hp _ _
  have hp' : ∑ x, p x = m := rfl
  have hq' : ∑ y, q y = m := Finset.sum_comm
  rcases (show 0 ≤ m from Finset.sum_nonneg fun x _ => hpx x).eq_or_lt with hz | hm
  · have hzero (x : X) (y : Y) : P x y = 0 := by
      have h₀ : P x y ≤ p x := Finset.single_le_sum (f := P x) (fun _ _ => hp _ _)
        (Finset.mem_univ _)
      have h₁ : p x ≤ m := Finset.single_le_sum (f := p) (fun x _ => hpx x) (Finset.mem_univ _)
      exact le_antisymm (h₀.trans (h₁.trans hz.ge)) (hp x y)
    simp [hzero]
  apply le_of_mul_le_mul_right _ hm
  have hstep (y : Y) :
      (∑ x, p x * (f x - b) ^ 2) * q y ≤
        (C * ∑ x, P x y * (f x - g y) ^ 2) * m := by
    have hmin := mean_square_min p f hpx hp' hm (g y)
    refine (mul_le_mul_of_nonneg_right hmin (hqy y)).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum _ _ C, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_right_comm (p x), ← mul_assoc C, mul_right_comm (C * P x y)]
    exact mul_le_mul_of_nonneg_right (hl x y) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun y _ => hstep y
  rw [← Finset.mul_sum, hq', ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun y x => P x y * (f x - g y) ^ 2)] at hsum
  simp only [← Finset.sum_mul]
  exact hsum

end UniqueCFT.Mixing

end
