module

public import UniqueCFT.Entropy.Inner.Saturation.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A positive secant controls the variation on both sides of its base
point. No bound on the derivative at the origin is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set

variable {a b g G : ℝ} {d q : ℝ → ℝ → ℝ}

theorem ArmLaw.limit_motion (h : ArmLaw d g) (ha : 0 < a) (hb : 0 < b) :
    |armLimit d b - armLimit d a| ≤ |b-a| / a * armLimit d a := by
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  rcases le_total a b with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.limit_mono ha.le hb.le he)),
      abs_of_nonneg (sub_nonneg.mpr he)]
    have ht := ratio_antitone h.limit_concave h.limit_zero.ge ha hb he
    have hu := (div_le_div_iff₀ hb ha).mp ht
    linarith only [hu]
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.limit_mono hb.le ha.le he)),
      abs_of_nonpos (sub_nonpos.mpr he)]
    have ht := ratio_antitone h.limit_concave h.limit_zero.ge hb ha he
    have hu := (div_le_div_iff₀ ha hb).mp ht
    linarith only [hu]

theorem ArmLaw.limit_error (h : ArmLaw d g) (hq : ArmLaw q G) (ha : 0 < a) (hb : 0 < b) :
    |armLimit d b - armLimit q b| ≤
      (1 + |b-a| / a) * |armLimit d a - armLimit q a| +
        2 * (|b-a| / a) * armLimit q a := by
  have ht := abs_sub_le (armLimit d b) (armLimit d a) (armLimit q b)
  have hu := abs_sub_le (armLimit d a) (armLimit q a) (armLimit q b)
  rw [abs_sub_comm (armLimit q a) (armLimit q b)] at hu
  have hf := mul_le_mul_of_nonneg_left (le_abs_self (armLimit d a - armLimit q a))
    (div_nonneg (abs_nonneg (b-a)) ha.le)
  linarith only [ht,hu,hf,h.limit_motion ha hb,hq.limit_motion ha hb]

theorem ArmLaw.contact_error (h : ArmLaw d g) (hq : ArmLaw q G) (ha : 0 < a) (hb : 0 < b) :
    |d a b - q a b| ≤ |armLimit d a - armLimit q a| + |armLimit d b - armLimit q b| +
      |armLimit d (a+b) - armLimit q (a+b)| := by
  rw [h.defect ha.le hb.le,hq.defect ha.le hb.le,
    show armLimit d a + armLimit d b - armLimit d (a+b) -
      (armLimit q a + armLimit q b - armLimit q (a+b)) =
      (armLimit d a - armLimit q a) + (armLimit d b - armLimit q b) -
        (armLimit d (a+b) - armLimit q (a+b)) by ring]
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end UniqueCFT.Entropy.Sweep
end
