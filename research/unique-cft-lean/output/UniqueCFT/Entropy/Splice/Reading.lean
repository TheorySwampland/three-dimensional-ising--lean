module

public import UniqueCFT.Entropy.Splice.Exchange
public import UniqueCFT.Entropy.Splice.Cover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! For any bounded portion of either exterior, the complete
conditional information is dominated by a prescribed pair of open
wings. The radius of the bounded wing is the same at every mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric MeasureTheory Filter

variable {g : Bend} {V : Set ℂ} {r b L N : ℝ} {S : Finset Site → ℝ}

theorem translated (ht : TranslationInvariant S) (hn : 0 < N) (r b L : ℝ) :
    Curve.reading S N (ball (pole r) r) (stream r b)
      ((fun z => z - pole r) ⁻¹' backward r b L) =
      Curve.reading S N (ball 0 r) (backward r b L) (forward r b) := by
  have hh := Curve.reading_frame ht hn 1 (pole r) (window_ball 0 r)
    (show Window (forward r b) from ⟨(forward_open _ _).measurableSet,forward_bounded _ _⟩)
    (show Window (backward r b L) from ⟨(backward_open _ _ _).measurableSet,backward_bounded _ _ _⟩)
  rw [show Curve.frame 1 (pole r) = (fun z => z-pole r) by
    funext z; simp [Curve.frame]] at hh
  have he : (fun z => z-pole r) ⁻¹' ball 0 r = ball (pole r) r := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero]
  rw [he,Curve.reading_symm S N (ball 0 r)] at hh
  exact hh

theorem rotated (ht : TranslationInvariant S) (hn : 0 < N) (g : Bend) (r : ℝ)
    (hv : Window V) :
    Curve.reading S N (g.flip (g.filled r)) g.active V =
      Curve.reading S N (g.filled r) g.active (g.flip V) := by
  let d : ℂ := ⟨g.X,-g.Y⟩
  have he : Curve.frame (-1) (-d) = g.rev := by
    funext z
    change rotation (-1) z - -d = d-z
    simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_mul,one_mul,neg_neg,
      sub_eq_add_neg,add_comm]
  have hh := Curve.reading_frame ht hn (-1) (-d) (g.window_filled r)
    g.window_active (flip_window g hv)
  rw [he] at hh
  change Curve.reading S N (g.flip (g.filled r)) (g.flip g.active) (g.flip (g.flip V)) = _ at hh
  rwa [g.flip_active,Layout.flip_flip] at hh

theorem Guard.wing (h : Guard g r b) (hv : Window V) (hh : V ⊆ reserveWing r b) :
    ∀ᶠ L in atTop, ∀ {S : Finset Site → ℝ}, Submodular S → TranslationInvariant S →
      ∀ {N : ℝ}, 0 < N → Curve.reading S N (g.filled r) g.active V ≤
        Curve.reading S N (ball 0 r) (backward r b L) (forward r b) := by
  obtain ⟨R,hR⟩ := ((g.window_filled r).union hv).bounded.exists_norm_le
  filter_upwards [eventually_gt_atTop (R + ‖pole r‖)] with L hL S hs ht N hn
  have hg := (windows h.reserve.pos b L).frame 1 (pole r)
  rw [show Curve.frame 1 (pole r) = (fun z => z-pole r) by
    funext z; simp [Curve.frame]] at hg
  have ha {z : ℂ} (hz : z ∈ g.filled r ∪ V) (ht : z ∈ wake r b) :
      z-pole r ∈ backward r b L := by
    refine ⟨ht.1,ht.2.1,?_,(norm_sub_le _ _).trans_lt
      ((add_le_add (hR _ hz) le_rfl).trans_lt hL)⟩
    simpa only [Complex.sub_re,pole,sub_zero] using ht.2.2
  rw [← translated ht hn]
  refine redistribute hs hn g.window_active (g.window_filled r) hv (window_ball _ _)
    hg.right_window hg.left_window (Y := sphere (pole r) r)
    ⟨isClosed_sphere.measurableSet,isBounded_sphere⟩ (volume.addHaar_sphere _ _)
    h.active (fun _ hz => (hh hz).imp (ha (Or.inr hz)) id) subset_union_right ?_ hg.gap.symm
  intro z hz
  exact (h.plate hz).imp (fun h₀ => h₀.imp (fun h₁ => h₁.imp id (ha (Or.inl hz))) id) id

end UniqueCFT.Entropy.Sweep.Splice
end
