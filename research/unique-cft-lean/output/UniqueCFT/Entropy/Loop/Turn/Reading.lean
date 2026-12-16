module

public import UniqueCFT.Entropy.Loop.Turn.Clock
public import UniqueCFT.Entropy.Loop.Turn.Panel
import Mathlib.Tactic.Linarith

/-! The two panel histories dominate the force gap of the original
unbounded shoulder, including the entire opposite wing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory Filter Panel TwoSided
open UniqueCFT.Entropy

variable {R δ t x y u M : ℝ} {S : Finset Site → ℝ}

namespace Passage

variable (h : Passage R δ)

def reading (S : Finset Site → ℝ) :=
  pair S (shell R δ) ((panel h.positive).doubleStage (64*R))
    ((panel h.positive).doubleRoom (64*R)) h.clock

theorem measurable_reading (S : Finset Site → ℝ) : Measurable (h.reading S) := by
  have g := h.frame
  exact (measurable_pressure_field S
    (window_history g.active (g.region.sdiff g.active) h.measurable_clock)
    (measurable_history g.active.measurable (g.region.sdiff g.active).measurable h.measurable_clock)).add
    (measurable_pressure_field S
      (window_history g.active (g.outer.sdiff g.region) h.measurable_clock.neg)
      (measurable_history g.active.measurable (g.outer.sdiff g.region).measurable
        h.measurable_clock.neg))

theorem reading_bound (hm : SiteBound S M) (z : ℂ) : |h.reading S z| ≤ M + M :=
  (abs_add_le _ _).trans (add_le_add (Repair.pressure_bound hm _ _)
    (Repair.pressure_bound hm _ _))

theorem reading_price (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    {D : ℝ} (hb : Budget S (Chart.aperture 2) D) :
    (∫ z in shell R δ, h.reading S z) ≤ D * (1 + log (2 + 64*R)) :=
  (h.frame.integral_pair hs ht hm h.measurable_clock h.untied_clock).trans_le
    (hb _ (mul_pos (by norm_num) h.positive) _ _ _ h.frame)

theorem reading_le (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (ht : t ∈ Ioo 0 δ) (hu : 0 < u) {z : ℂ} (hz : h.clock z = -t) :
    pressure S (rotation (Circle.exp (-t)) ⁻¹' left (radius R t) (incline t)) z -
      pressure S (rotation (Circle.exp (-t)) ⁻¹' joint (radius R t) (incline t) u (incline t)) z ≤
        h.reading S z :=
  h.frame.pressure_pair hs hm he h.measurable_clock
    ((left_measurableSet _ _).preimage (rotation _).continuous.measurable)
    ((joint_measurableSet _ _ _ _).preimage (rotation _).continuous.measurable)
    (sandwiched h.toRange ht hu h.strict hz h.at_clock)

theorem reading_nonneg (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (ht : t ∈ Ioo 0 δ) (hx : x ∈ Ioo 0 (64*R)) :
    0 ≤ h.reading S (mark x (roof R t x)) := by
  refine le_trans (sub_nonneg.mpr ?_) (h.reading_le hs hm he ht zero_lt_one
    (h.at_front ht hx).2)
  exact pressure_antitone hs hm
    ((left_measurableSet _ _).preimage (rotation _).continuous.measurable)
    ((joint_measurableSet _ _ _ _).preimage (rotation _).continuous.measurable)
    (preimage_mono (left_joint _ _ _ _)) _

theorem reading_dominates (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (ht : t ∈ Ioo 0 δ) (hu : 0 < u) (hy : 0 < y)
    (hx : (arm (radius R t) t (incline t) y).re < 64*R) :
    fromLeft S (radius R t) (incline t) u (incline t) y ≤
      h.reading S (-(arm (radius R t) t (incline t) y)) := by
  have ha := h.angle (Ioo_subset_Icc_self ht)
  have hw := (h.at_front ht ⟨arm_re_pos ha hy,hx⟩).2
  rw [roof,←arm_im ha hy] at hw
  rw [←rotated_difference S _ t]
  exact h.reading_le hs hm he ht hu hw

end Passage
end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
