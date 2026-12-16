module

public import UniqueCFT.Entropy.Splice.Inward.Place
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The fixed lower gap is already known at every root. Moving the
remaining parts of the condition into the two open wings leaves only
three circumferences, all null under common placement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Anchor Metric Set MeasureTheory Filter

def seam (r s d : ℝ) := rim r ∪ frontier (apron s d)

variable {r b s d L N : ℝ} {A B V : Set ℂ} {S : Finset Site → ℝ}

theorem seam_window (r s d : ℝ) : Window (seam r s d) :=
  (rim_window r).union ⟨isClosed_frontier.measurableSet,
    (isBounded_ball.subset (show apron s d ⊆ ball 0 d from sdiff_subset)).closure.subset
      frontier_subset_closure⟩

theorem seam_null (r s d : ℝ) : volume (seam r s d) = 0 := by
  refine measure_union_null (volume.addHaar_sphere _ _) ?_
  apply measure_mono_null _ (measure_union_null (volume.addHaar_sphere (0:ℂ) d)
    (volume.addHaar_sphere (-pole s) s))
  have hh : frontier (closedBall (-pole s) s)ᶜ ⊆ sphere (-pole s) s := by
    rw [frontier_compl]
    exact frontier_closedBall_subset_sphere
  exact (frontier_inter_subset _ _).trans (union_subset_union
    (inter_subset_left.trans frontier_ball_subset_sphere) (inter_subset_right.trans hh))

private theorem cut {z : ℂ} (hz : z ∉ apron s d) :
    z ∉ closure (apron s d) ∨ z ∈ seam r s d := by
  by_cases hc : z ∈ closure (apron s d)
  · exact Or.inr (Or.inr ⟨hc,fun hi => hz (interior_subset hi)⟩)
  exact Or.inl hc

theorem Place.reading_of_bound (h : Place r b s d A B V)
    (ha : Window A) (hb : Window B) (hv : Window V)
    (hL : ∀ z ∈ B ∪ V, ‖z-pole r‖ < L) (hs : Submodular S) (hn : 0 < N) :
    Curve.reading S N B A V ≤
      Curve.reading S N (ground r b s d L) (right r b s d) (left r b s d L) := by
  have hw := placed h.radius b s d L
  have ht {z : ℂ} (hz : z ∈ B ∪ V) (hy : z ∈ wake r b) : z ∈ trail r b L :=
    trail_mem hy (hL z hz)
  refine redistribute hs hn ha hb hv hw.base_window hw.left_window hw.right_window
    (seam_window r s d) (seam_null _ _ _) ?_ ?_ (h.ground_le L) ?_ hw.gap
  · intro z hz
    rcases h.active hz with hx|hx
    · have he : z ∉ apron s d := fun hk =>
        disjoint_left.mp h.disjoint hz (h.fill ⟨Or.inl hx,hk⟩)
      exact (cut he).imp (fun hu => ⟨hx,hu⟩) id
    exact Or.inr (Or.inl hx)
  · intro z hz
    rcases h.other hz with hx|hx
    · have he : z ∉ apron s d := fun hk =>
        disjoint_left.mp h.opposite hz (h.fill ⟨Or.inr hx,hk⟩)
      exact (cut he).imp (fun hu => ⟨ht (Or.inr hz) hx,hu⟩) id
    exact Or.inr (Or.inl hx)
  intro z hz
  rcases h.cover hz with (hx|hx)|hx
  · have hu : z ∈ stream r b ∪ trail r b L := hx.imp id (ht (Or.inl hz))
    by_cases he : z ∈ apron s d
    · exact Or.inl (Or.inr (Or.inr ⟨hu,he⟩))
    rcases cut (r := r) he with hk|hk
    · exact Or.inl (Or.inl (hu.imp (fun h₁ => ⟨h₁,hk⟩) (fun h₂ => ⟨h₂,hk⟩)))
    exact Or.inr hk
  · exact Or.inl (Or.inr (Or.inl hx))
  exact Or.inr (Or.inl hx)

theorem Place.reading (h : Place r b s d A B V) (ha : Window A) (hb : Window B) (hv : Window V) :
    ∀ᶠ L in atTop, ∀ {S : Finset Site → ℝ}, Submodular S → ∀ {N : ℝ}, 0 < N →
      Curve.reading S N B A V ≤
        Curve.reading S N (ground r b s d L) (right r b s d) (left r b s d L) := by
  obtain ⟨R,hR⟩ := (hb.union hv).bounded.exists_norm_le
  filter_upwards [eventually_gt_atTop (R+‖pole r‖)] with L hL S hs N hn
  exact h.reading_of_bound ha hb hv (fun z hz =>
    (norm_sub_le _ _).trans_lt ((add_le_add (hR z hz) le_rfl).trans_lt hL)) hs hn

end UniqueCFT.Entropy.Sweep.Splice.Inward
end
