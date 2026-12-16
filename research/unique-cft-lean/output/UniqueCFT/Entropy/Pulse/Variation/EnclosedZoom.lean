module

public import UniqueCFT.Entropy.Pulse.Variation.Zoom
public import UniqueCFT.Geometry.Pulse.Station.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The forward and inverse local coordinates have the same linear
time increment. Both preserve the strict section bound of a spacelike
boundary, with a constant depending on the chosen boost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge Set

theorem enclosed_zoom (R : ℝ) (i : Bool) (x c : ℝ) {t : ℝ}
    (ht : 0 < t) {U : Set Point} (h : Slice.Enclosed U) :
    Slice.Enclosed (zoom R i x c t '' U) := by
  refine h.chart (zoomEquiv R i x c ht) (zoom_spacelike i x c ht) ?_ ?_
  · intro V hv
    refine hv.transform (zoom R i x c t) ?_ (-orient i t/2) 0 (orient i t⁻¹/2) ?_
    · intro p q
      cases i <;> simp only [Slice.square,zoom,boost,orient_true,orient_false] <;>
        field_simp <;> ring
    · intro p q
      cases i <;> simp only [time,zoom,boost,orient_true,orient_false,div_eq_mul_inv] <;> ring
  · intro V hv
    refine hv.transform (unzoom R i x c t) ?_ (-orient i t/2) 0 (orient i t⁻¹/2) ?_
    · intro p q
      cases i <;> simp only [Slice.square,unzoom,orient_true,orient_false] <;>
        field_simp <;> ring
    · intro p q
      cases i <;> simp only [time,unzoom,orient_true,orient_false,div_eq_mul_inv] <;> ring

end UniqueCFT.Entropy.Pulse.Variation
end
