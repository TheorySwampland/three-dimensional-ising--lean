module

public import UniqueCFT.Conformal.Modular.Inclusion.Shift

/-!
# The reflection relations of the canonical shift

The boundary at 1/2 determines the reflection of the unit shift. The
point 2 on the opposite ray identifies the product of the two polar
antiunitaries. No relative commutant cyclicity is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E}
    (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (hs : HalfSided M N)

theorem shift_add (s t : ℝ) (x : E) :
    shift hin hs s (shift hin hs t x) = shift hin hs (s+t) x :=
  DFunLike.congr_fun ((shift hin hs).add s t).symm x

theorem shift_zero (x : E) : shift hin hs 0 x = x := by
  rw [(shift hin hs).zero]
  rfl

private theorem reflect_negative {r : ℝ} (hr : 0 < r) (x : E) :
    polar N (shift hin hs (-r) x) = shift hin hs r (polar N x) := by
  obtain ⟨y,rfl⟩ := (unitary N (Real.log r)).surjective x
  change polar N (shift hin hs (-r) (motion N (Real.log r) y)) =
    shift hin hs r (polar N (motion N (Real.log r) y))
  have h₁ := shift_scale_apply hin hs hr (-1) y
  have h₂ := shift_scale_apply hin hs hr 1 (polar N y)
  rw [mul_neg_one] at h₁
  rw [mul_one] at h₂
  rw [← h₁, polar_motion, polar_motion, ← h₂, shift_one, polar_twice, shift_neg_one]

theorem shift_reflect (t : ℝ) (x : E) :
    polar N (shift hin hs t x) = shift hin hs (-t) (polar N x) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa only [neg_neg] using reflect_negative hin hs (neg_pos.mpr ht) x
  · rw [neg_zero, shift_zero, shift_zero]
  · have he := reflect_negative hin hs ht (polar N x)
    rw [polar_twice] at he
    rw [← he, polar_twice]

/-- The two modular conjugations differ by twice the shift. -/
theorem shift_two (x : E) :
    polar N (polar M x) = shift hin hs 2 x := by
  obtain ⟨y,rfl⟩ := (unitary N (Real.log 2)).surjective x
  have he := ratio_large hin hs (by norm_num : (1 : ℝ) < 2) y
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, neg_zero, upper, bottom, neg_zero,
    motion_zero, motion_zero, ← shift_one hin hs,
    shift_scale_apply hin hs (by norm_num : (0 : ℝ) < 2), mul_one] at he
  exact he

/-- At unit time the shift intertwines the two modular conjugations. -/
theorem shift_polar (x : E) :
    polar N (shift hin hs 1 x) = shift hin hs 1 (polar M x) := by
  have he := shift_two hin hs (polar M x)
  rw [polar_twice] at he
  rw [shift_reflect, he, shift_add, show (-1 : ℝ) + 2 = 1 by norm_num]

theorem shift_reflect_left (t : ℝ) (x : E) :
    polar M (shift hin hs t x) = shift hin hs (-t) (polar M x) := by
  apply (shift hin hs 1).injective
  have he (a : ℝ) (y : E) :
      shift hin hs 1 (shift hin hs a y) = shift hin hs a (shift hin hs 1 y) := by
    rw [shift_add, shift_add, add_comm]
  rw [← shift_polar, he, shift_reflect, he, shift_polar]

end UniqueCFT.Modular.Inclusion
end
