module

public import UniqueCFT.Geometry.RepairSplit

/-! For a nonnegative deficit the absolute interior cost is exactly the
integral over the arc in the forward angular coordinate. The two
contact half-windows are removed at their actual, unscaled widths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairField

open Real MeasureTheory Set

def opening (u v : Plane) := |angle v - angle u|

def drop (F : RepairField) (p u : Plane) (s δ φ : ℝ) :=
  F.deficit s (position p (angle u) s δ φ)

variable (F : RepairField) {p u v : Plane} {s β : ℝ}

theorem opening_pos (hd : 0 < s * (angle v - angle u)) : 0 < opening u v :=
  abs_pos.mpr (right_ne_zero_of_mul hd.ne')

theorem signed_opening (hd : 0 < s * (angle v - angle u)) :
    Real.sign s * opening u v = angle v - angle u := by
  rcases mul_pos_iff.mp hd with ⟨hs, h⟩ | ⟨hs, h⟩
  · rw [sign_of_pos hs, one_mul, opening, abs_of_pos h]
  rw [sign_of_neg hs, neg_mul, one_mul, opening, abs_of_neg h, neg_neg]

theorem window_length (hd : 0 < s * (angle v - angle u)) (β : ℝ) :
    opening u v * fraction u v s β = β / 2 := by
  rw [fraction, ← mul_div_assoc, ← mul_assoc, mul_comm (opening u v), signed_opening hd,
    mul_div_cancel_left₀ _ (right_ne_zero_of_mul hd.ne')]

theorem drop_path (hu : normal (angle u) = u) (hd : 0 < s * (angle v - angle u))
    (p : Plane) (t : ℝ) : F.drop p u s 1 (opening u v * t) =
      F.deficit s (arcPath p u v s t) := by
  rw [drop, position, one_mul, ← mul_assoc, signed_opening hd, hu, arcPath, arcAngle, mul_comm t]

theorem mass (hu : normal (angle u) = u) (hd : 0 < s * (angle v - angle u))
    (hb : 0 ≤ β) (hw : β ≤ opening u v)
    (hp : ∀ θ, 0 ≤ F.deficit s (circleArc p u s θ)) :
    (F.middle p u v s β).mass =
      ∫ φ in (β / 2)..(opening u v - β / 2), F.drop p u s 1 φ := by
  let q := fraction u v s β
  have hq : q ∈ Icc (0 : ℝ) (1 / 2) := fraction_mem hd hb hw
  have he : opening u v * q = β / 2 := window_length hd β
  have hf : opening u v * (1-q) = opening u v - β / 2 := by rw [mul_sub, mul_one, he]
  have hs : Ioc q (1 - q) ⊆ Icc (0 : ℝ) 1 :=
    fun _ h => ⟨hq.1.trans h.1.le, h.2.trans (sub_le_self _ hq.1)⟩
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := q) (b := 1-q)
    (F.drop p u s 1) (opening u v)
  rw [hf, he, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith [hq.2])] at hi
  have hv (t : ℝ) : |(F.middle p u v s β).density t| =
      (Ioc q (1-q)).indicator (fun w => opening u v * F.drop p u s 1 (opening u v * w)) t := by
    by_cases ht : t ∈ Ioc q (1-q)
    · simp only [middle, show fraction u v s β = q from rfl, indicator_of_mem ht, abs_mul, abs_neg,
        F.drop_path hu hd p t]
      rw [abs_of_nonneg (show 0 ≤ F.deficit s (arcPath p u v s t) from hp _)]
      rfl
    simp only [middle, show fraction u v s β = q from rfl, indicator_of_notMem ht, abs_zero]
  rw [ArcPressure.mass, ← hi]
  simp_rw [hv]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hs]

end UniqueCFT.Geometry.RepairField
end
