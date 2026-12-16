module

public import UniqueCFT.Entropy.Splice.Bent.Cone
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! Uniform comparison in the bent frame at the first endpoint.
Only the unused part needs a prescribed outer bound. The host of
the two wings can be held fixed through the angular sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric MeasureTheory Filter Geometry Geometry.RepairArc

variable {g g₀ : Bend} {A V : Set ℂ} {r b L N : ℝ} {S : Finset Site → ℝ}

theorem Guard.bent_wing_uniform (h : Guard g r b) (hT : 4 ≤ g₀.T)
    (hr : r ≤ 1/1000) (hL : 0 ≤ L) (hA : Window A) (hV : Window V)
    (ha : A ⊆ bend '' g.active) (hv : V ⊆ refuge g₀ (RepairRadius.small r) (bentWidth r b))
    (hl : V ⊆ ball 0 L) (hs : Submodular S) (ht : TranslationInvariant S) (hn : 0 < N) :
    Curve.reading S N (bend '' g.filled r) A V ≤
      Curve.reading S N (ball 0 (RepairRadius.small r))
        (tail g₀ (RepairRadius.small r) (bentWidth r b) (L+10))
        (head g₀ (RepairRadius.small r) (bentWidth r b)) := by
  let s := RepairRadius.small r
  have hp : 0 < s := Bent.pos h.reserve.pos
  have hw := compact_windows g₀ hp (bentWidth r b) (L+10)
  have hg := hw.frame 1 (pole s)
  have hi := Curve.reading_frame ht hn 1 (pole s) hw.base_window hw.right_window hw.left_window
  have he : Curve.frame 1 (pole s) = (fun z => z-pole s) := by
    funext z
    simp [Curve.frame]
  have hc : (fun z => z-pole s) ⁻¹' ball 0 s = ball (pole s) s := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero]
  rw [he,hc] at hg hi
  have hn' : ‖pole s‖ ≤ s := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [pole,abs_zero,zero_add,abs_neg,abs_of_pos hp,le_refl])
  have hR {z : ℂ} (hz : z ∈ bend '' g.filled r ∪ V) : ‖z‖ ≤ L+3 := by
    rcases hz with ⟨z,hz,rfl⟩|hz
    · exact (Bent.size (Bent.below_filled g r z hz)).trans (le_add_of_nonneg_left hL)
    have hu := hl hz
    rw [mem_ball,dist_zero_right] at hu
    linarith only [hu]
  have hw' {z : ℂ} (hz : z ∈ bend '' g.filled r ∪ V)
      (hh : z ∈ behind g₀ s (bentWidth r b)) :
      z-pole s ∈ tail g₀ s (bentWidth r b) (L+10) := by
    refine ⟨⟨hh.1.1,hh.1.2.1,?_,(norm_sub_le _ _).trans_lt ?_⟩,hh.2⟩
    · simpa only [Complex.sub_re,pole,sub_zero] using hh.1.2.2
    have hu : s ≤ r := Bent.small_le h.reserve.pos
    linarith only [hR hz,hn',hu,hr]
  have hf : ball (pole s) s ⊆ bend '' g.filled r := by
    rw [show ball (pole s) s = bend '' ball (pole r) r from
      (Bent.image_disk h.reserve.pos hr).symm]
    exact image_mono subset_union_right
  rw [Curve.reading_symm S N (ball 0 s),← hi]
  refine redistribute hs hn hA (Bent.filled_window g r) hV hg.base_window
    hg.right_window hg.left_window (Y := sphere (pole s) s)
    ⟨isClosed_sphere.measurableSet,isBounded_sphere⟩ (volume.addHaar_sphere _ _)
    (ha.trans (h.bent_active hT)) (fun _ hz => (hv hz).imp (hw' (Or.inr hz)) id)
    hf ?_ hg.gap.symm
  intro z hz
  exact (h.bent_plate hT hz).imp (fun h₀ => h₀.imp (fun h₁ => h₁.imp id (hw' (Or.inl hz))) id) id

theorem Guard.bent_wing (h : Guard g r b) (hT : 4 ≤ g.T)
    (hr : r ≤ 1/1000) (hA : Window A) (hV : Window V)
    (ha : A ⊆ bend '' g.active) (hv : V ⊆ refuge g (RepairRadius.small r) (bentWidth r b)) :
    ∀ᶠ L in atTop, ∀ {S : Finset Site → ℝ}, Submodular S → TranslationInvariant S →
      ∀ {N : ℝ}, 0 < N → Curve.reading S N (bend '' g.filled r) A V ≤
        Curve.reading S N (ball 0 (RepairRadius.small r))
          (tail g (RepairRadius.small r) (bentWidth r b) L)
          (head g (RepairRadius.small r) (bentWidth r b)) := by
  obtain ⟨R,hR⟩ := hV.bounded.exists_norm_le
  filter_upwards [eventually_gt_atTop (max R 0 + 10)] with L hL S hs ht N hn
  have hl : V ⊆ ball 0 (L-10) := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    exact (hR z hz).trans_lt (by linarith only [hL,le_max_left R 0])
  have he := h.bent_wing_uniform hT hr
    (show 0 ≤ L-10 by linarith only [hL,le_max_right R 0]) hA hV ha hv hl hs ht hn
  rwa [sub_add_cancel] at he

end UniqueCFT.Entropy.Sweep.Splice
end
