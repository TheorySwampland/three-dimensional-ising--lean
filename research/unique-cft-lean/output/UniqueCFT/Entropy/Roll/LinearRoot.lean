module

public import UniqueCFT.Entropy.Roll.LinearGain
public import UniqueCFT.Entropy.Roll.LinearLoss
import Mathlib.Tactic.Linarith

/-! The sampled information at the marked site and its radial error
control the actual pressure of any observed history fitting between
the past sweep and the additional probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear.Run

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Entropy.Sweep.Roll.Guard

variable {R κ h s θ η y M : ℝ} {A W : Set ℂ} {S : Finset Site → ℝ}
  (g : Run R κ h)
include g

theorem mark_far (ht : s ∈ Ioo 0 h) (hη : 0 < η) (hθ : θ ∈ sector κ η)
    (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    mark R κ s θ ∉ W := by
  have hu := (lt_add_of_pos_right κ hη).trans hθ.2
  apply Set.disjoint_left.mp hd
  exact ⟨g.mark_enters (Ioo_subset_Icc_self ht) hu ht.2 le_rfl,
    by rw [mem_closedBall,dist_zero_right,not_le]; exact g.mark_outside ht hu⟩

theorem amount_eq (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h) (hη : 0 < η)
    (hθ : θ ∈ sector κ η) (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    amount S R κ W (mark R κ s θ) =
      rootCost S (swept R κ s) (mark R κ s θ) -
        rootCost S (swept R κ s ∪ W) (mark R κ s θ) := by
  have hp := Ioo_subset_Icc_self ht
  have hu := (lt_add_of_pos_right κ hη).trans hθ.2
  have ha := window_swept R g.slope.1.le s
  have hb := ha.union hw
  have hn := g.mark_out hp hu
  rw [amount,rootCost_finite hs.submod hs.site ha hn,rootCost_finite hs.submod hs.site hb
    (fun hz => hz.elim hn (g.mark_far ht hη hθ hd)),
    ← integral_sub (rooted_integrable hs.site ha _) (rooted_integrable hs.site hb _)]
  apply integral_congr_ae
  filter_upwards with a
  rw [gain,siteGain_eq,g.clock_mark hp hu,sites_union ha.bounded hw.bounded]

theorem amount_nonneg (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h) (hη : 0 < η)
    (hθ : θ ∈ sector κ η) (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    0 ≤ amount S R κ W (mark R κ s θ) := by
  have ha := window_swept R g.slope.1.le s
  rw [g.amount_eq hs ht hη hθ hw hd]
  exact sub_nonneg.mpr (rootCost_antitone hs.submod hs.site ha.measurable
    (ha.union hw).measurable subset_union_left _)

theorem root_bound (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h)
    (hy : 4*h ≤ y*R) (hη : 0 < η) (hθ : θ ∈ sector κ η)
    (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W)
    (ha : MeasurableSet A) (hi : ∀ z ∈ A, z+(s:ℂ) ∈ swept R κ s ∪ W) :
    rootMean S (live R κ s) - rootCost S A (capPoint (live R κ s) 0 θ) ≤
      amount S R κ W (mark R κ s θ) + remoteLoss S y η (live R κ s) := by
  have hb := shift_window ((window_swept R g.slope.1.le s).union hw) s
  have hh := rootCost_antitone hs.submod hs.site ha hb.measurable
    (fun z hz => hi z hz) (capPoint (live R κ s) 0 θ)
  rw [shift_root,mark_translate] at hh
  rw [g.amount_eq hs ht hη hθ hw hd]
  linarith only [hh,g.history_bound hs (Ioo_subset_Icc_self ht) hy hη hθ]

end UniqueCFT.Geometry.Roll.Linear.Run
end
