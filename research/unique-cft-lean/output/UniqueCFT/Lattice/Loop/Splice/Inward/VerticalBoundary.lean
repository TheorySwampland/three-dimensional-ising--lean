module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalLine
public import UniqueCFT.Lattice.Loop.Splice.Inward.Curve
public import UniqueCFT.Lattice.Loop.ContactRegion
public import UniqueCFT.Lattice.Curve.Window

/-! Rectifiable boundaries for the reversed vertical trial. The
exterior may be unbounded; its frontier remains on the bounded
observation. The two auxiliary arms are in the same straight frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Set Metric Narrow Curve Bornology

variable {p : Track} {B U V : Set ℂ} {q a b : ℝ} (h : Vertical p B U V)

include h in
theorem whole_cover : CurveCover (frontier (U ∪ B ∪ V)) :=
  cover_union (cover_union h.left_curve h.base_curve) h.right_curve

theorem external_cover (hq : 0 < q) :
    CurveCover (frontier (h.line q hq).B) := by
  change CurveCover (frontier (closure (U ∪ B ∪ V))ᶜ)
  rw [frontier_compl]
  exact h.whole_cover.mono frontier_closure_subset

theorem port_cover (p : Track) (hq : 0 < q) (i j : Bool) :
    CurveCover (frontier (arm p q i j)) ∧ IsBounded (arm p q i j) := by
  have hp : 0 ≤ 3*q := mul_nonneg (by norm_num) hq.le
  cases i
  · exact ⟨cover_left _ _ hp,(frame_window _ _ (window_openWing _ _ _)).bounded⟩
  exact ⟨cover_right _ _ hp,(frame_window _ _ (window_openWing _ _ _)).bounded⟩

theorem regions_of_valid (hq : 0 < q) (hc : CurveCover (frontier (room p q)))
    (hv : (h.line q hq).Valid) : (h.line q hq).gate.Regions := by
  have hh : CurveCover (frontier (h.line q hq).hole) := by
    change CurveCover (frontier (room p q)ᶜ)
    rwa [frontier_compl]
  exact hv.regions h.left_curve h.right_curve ((h.external_cover hq).frontier_diff hh) hh
    (fun c => level_re c _) (fun _ _ => ⟨(CurveCover.sphere _ _).mono
      frontier_ball_subset_sphere,isBounded_ball⟩) (fun _ _ _ => port_cover _ hq _ _)

theorem flex_regions_of_valid (hq : 0 < q) (hc : CurveCover (frontier (room p q)))
    (H : (h.line q hq).Bend a b) (hv : ((h.line q hq).flex H).Valid) :
    ((h.line q hq).flex H).gate.Regions := by
  have hh : CurveCover (frontier (h.line q hq).hole) := by
    change CurveCover (frontier (room p q)ᶜ)
    rwa [frontier_compl]
  exact hv.regions h.left_curve h.right_curve ((h.external_cover hq).frontier_diff hh) hh
    (H.level (fun c => level_re c _)) (fun _ _ => ⟨(CurveCover.sphere _ _).mono
      frontier_ball_subset_sphere,isBounded_ball⟩) (fun _ _ _ => port_cover _ hq _ _)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
