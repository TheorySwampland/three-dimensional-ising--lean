module

public import UniqueCFT.Entropy.Loop.Corner.Profile
public import UniqueCFT.Entropy.Loop.Corner.StripRate
import Mathlib.Tactic.Linarith

/-! Four horizontal readings give the complete strip entropy.
Each is in coordinates measured from the nearest endpoint or from the joint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set Real MeasureTheory

variable {S : Finset Site → ℝ} {M s β T : ℝ}

theorem cap_integral (h : StripEntropy S M) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hT : 0 < T) :
    (∫ y in Ioo 0 (2*T), reading S s β T y) = stripRate S (2*T) :=
  front_integral h (mul_pos two_pos hT) (measurable_cap s β T) (cap_bounded s β T)
    (cap_untied hs hb T)

theorem integrable_reading_at (hm : SiteBound S M) (s β T : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (a b : ℝ) :
    IntegrableOn (fun y => reading S s β T (g y)) (Ioo a b) :=
  Integrable.of_bound ((measurable_reading S s β T).comp hg).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact Inner.Polygon.rootCost_bound hm _ _)

theorem cap_four (h : StripEntropy S M) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hT : 0 < T) :
    (∫ y in Ioo 0 (T/2), reading S s β T y) +
    (∫ y in Ioo 0 (T/2), reading S s β T (T-y)) +
    (∫ y in Ioo 0 (T/2), reading S s β T (T+y)) +
    (∫ y in Ioo 0 (T/2), reading S s β T (2*T-y)) = stripRate S (2*T) := by
  let f := reading S s β T
  have hi (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (integrable_reading_at h.site s β T measurable_id' a b)
  rw [← cap_integral h hs hb hT]
  simp only [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (half_pos hT).le,
    ← intervalIntegral.integral_of_le (mul_pos two_pos hT).le]
  rw [intervalIntegral.integral_comp_sub_left f T,
    intervalIntegral.integral_comp_add_left f T,
    intervalIntegral.integral_comp_sub_left f (2*T),sub_zero,sub_zero,add_zero,
    show T - T/2 = T/2 by linarith,show 2*T - T/2 = T+T/2 by linarith,
    intervalIntegral.integral_add_adjacent_intervals (hi 0 (T/2) (by linarith))
      (hi (T/2) T (by linarith)),
    intervalIntegral.integral_add_adjacent_intervals (hi 0 T hT.le) (hi T (T+T/2) (by linarith)),
    intervalIntegral.integral_add_adjacent_intervals (hi 0 (T+T/2) (by linarith))
      (hi (T+T/2) (2*T) (by linarith))]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
