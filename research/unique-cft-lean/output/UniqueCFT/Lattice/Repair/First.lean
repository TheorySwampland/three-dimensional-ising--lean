module

public import UniqueCFT.Entropy.Repair.FreeMargin
public import UniqueCFT.Entropy.Repair.FreeWindow
public import UniqueCFT.Entropy.Splice.Bent.Reading
public import UniqueCFT.Entropy.Splice.Bent.Retreat
import Mathlib.Tactic.Linarith

/-! The first part of the exterior fits a fixed pair of windows.
The bound holds at every mesh and every cutoff above twenty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc Geometry.RepairRadius
open BackPlace (Controls)

variable {g g₀ : Bend} {β b ρ L N : ℝ} {S : Finset Site → ℝ}

theorem first_le (h : Controls g β b ρ) (hw : g.X ≤ 1024*g.d)
    (hd : 64*g.X^2 ≤ ρ*g.d) (hg : g₀.d ≤ g.d) (hT : g.T ≤ g₀.T) (hL : 20 ≤ L)
    (hs : Submodular S) (ht : TranslationInvariant S) (hn : 0 < N) :
    Curve.reading S N (first g) (active g) (keep g b ρ) ≤
      Curve.reading S N (ball 0 (small (1/1000)))
        (tail g₀ (small (1/1000)) (bentWidth (1/1000) b) L)
        (head g₀ (small (1/1000)) (bentWidth (1/1000) b)) := by
  have hu : Controls g β b (1/1000) :=
    ⟨h.opening,h.range,h.large,h.small,by norm_num⟩
  have hc := common_guard hu hw
    (hd.trans (mul_le_mul_of_nonneg_right h.reserve.2 g.radius.le))
  have hl : keep g b ρ ⊆ ball 0 (L-10) :=
    (inter_subset_right.trans inter_subset_right).trans
      (ball_subset_ball (show 10 ≤ L-10 by linarith only [hL]))
  have hv : keep g b ρ ⊆ refuge g₀ (small (1/1000)) (bentWidth (1/1000) b) :=
    (inter_subset_right.trans inter_subset_left).trans (refuge_mono hg hT)
  have he := hc.bent_wing_uniform (h.range.1.trans hT) le_rfl
    (show 0 ≤ L-10 by linarith only [hL]) (active_window g) (window_keep h)
    (image_mono sdiff_subset) hv hl hs ht hn
  rwa [sub_add_cancel] at he

end UniqueCFT.Entropy.Repair.Warp
end
