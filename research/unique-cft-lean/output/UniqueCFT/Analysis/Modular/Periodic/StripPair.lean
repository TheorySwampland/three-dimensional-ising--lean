module

public import UniqueCFT.Analysis.Modular.Periodic.StripLine
import Mathlib.Tactic.Linarith

/-! A local criterion for analyticity on a pair of adjacent strips.
The values on the common horizontal boundary are part of both closed
strips, so agreement there is encoded in the two restrictions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex Set Filter
open scoped Topology

variable {a : ℝ} {F G H : ℂ → ℂ} {q : ℂ}

private theorem isOpen_band (u v : ℝ) : IsOpen {z : ℂ | u < z.im ∧ z.im < v} :=
  isOpen_Ioo.preimage continuous_im

/-- Holomorphicity at every point of the double strip. -/
theorem differentiableAt_strip_pair (hq : q.im = a)
    (hF : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a})
    (hG : DifferentiableOn ℂ G {z | 0 < z.im ∧ z.im < a})
    (hcF : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a})
    (hcG : ContinuousOn G {z | 0 ≤ z.im ∧ z.im ≤ a})
    (hf : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → H z = F z)
    (hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → H (z + q) = G z)
    {z : ℂ} (hl : 0 < z.im) (hr : z.im < a + a) : DifferentiableAt ℂ H z := by
  have hg' (w : ℂ) (hw : a ≤ w.im) (hw' : w.im ≤ a + a) : H w = G (w - q) := by
    simpa only [sub_add_cancel] using hg (w - q)
      (by rw [sub_im, hq]; linarith) (by rw [sub_im, hq]; linarith)
  have hu : ContinuousOn H {w | 0 ≤ w.im ∧ w.im ≤ a} :=
    hcF.congr fun w hw => hf w hw.1 hw.2
  have hv : ContinuousOn H {w | a ≤ w.im ∧ w.im ≤ a + a} := by
    have hm : MapsTo (fun w : ℂ => w - q) {w | a ≤ w.im ∧ w.im ≤ a + a}
        {w | 0 ≤ w.im ∧ w.im ≤ a} := by
      intro w hw
      change 0 ≤ (w - q).im ∧ (w - q).im ≤ a
      rw [sub_im, hq]
      exact ⟨sub_nonneg.mpr hw.1, sub_le_iff_le_add.mpr hw.2⟩
    exact (hcG.comp (continuous_id.sub continuous_const).continuousOn hm).congr
      fun w hw => hg' w hw.1 hw.2
  have hc : ContinuousOn H {w | 0 < w.im ∧ w.im < a + a} := by
    refine (hu.union_of_isClosed hv (isClosed_Icc.preimage continuous_im)
      (isClosed_Icc.preimage continuous_im)).mono ?_
    intro w hw
    exact (le_total w.im a).imp (fun h => ⟨hw.1.le, h⟩) (fun h => ⟨h, hw.2.le⟩)
  refine (differentiableOn_of_horizontal (a := a) (isOpen_band _ _) hc ?_).differentiableAt
    ((isOpen_band _ _).mem_nhds ⟨hl, hr⟩)
  intro w hw hwa
  rcases lt_or_gt_of_ne hwa with h | h
  · have hm := (isOpen_band 0 a).mem_nhds (show w ∈ _ from ⟨hw.1, h⟩)
    refine (hF.differentiableAt hm).congr_of_eventuallyEq ?_
    filter_upwards [hm] with x hx using hf x hx.1.le hx.2.le
  · have hm := (isOpen_band a (a+a)).mem_nhds (show w ∈ _ from ⟨h, hw.2⟩)
    have hu' : 0 < (w-q).im ∧ (w-q).im < a := by
      rw [sub_im, hq]
      exact ⟨sub_pos.mpr h, sub_lt_iff_lt_add.mpr hw.2⟩
    have hd := hG.differentiableAt ((isOpen_band _ _).mem_nhds hu')
    refine (hd.comp w (differentiableAt_id.sub_const q)).congr_of_eventuallyEq ?_
    filter_upwards [hm] with x hx using hg' x hx.1.le hx.2.le

end UniqueCFT.Modular
end
