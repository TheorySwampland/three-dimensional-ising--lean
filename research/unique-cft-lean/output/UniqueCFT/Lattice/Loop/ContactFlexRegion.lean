module

public import UniqueCFT.Lattice.Loop.ContactFlexValid

/-! Rectifiable boundaries for the trimmed, reparametrized first cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve Narrow Reverse

variable (p : Board) {a b c : ℝ}

theorem trimmed_cover (c : ℝ) (he : CurveCover (frontier p.E)) :
    CurveCover (frontier (p.trimmed c).hole) := by
  have hh : Wall p.hole := (p.hole_cover he).mono inter_subset_left
  exact (hh.inter ((lines_side _).abs.lt c)).cover
    fun _ hz => (p.bound_E hz.1.1).trans (by norm_num)

theorem trimmed_flex_regions (h : (p.trimmed c).Bend a b) (hbc : b < c) (hc : c < 2*p.ρ)
    (he : CurveCover (frontier p.E)) (hu : CurveCover (frontier p.U))
    (hv : CurveCover (frontier p.V)) : ((p.trimmed c).flex h).gate.Regions :=
  (p.trimmed_flex_valid h hbc hc).regions hu hv (he.frontier_diff (p.trimmed_cover c he))
    (p.trimmed_cover c he) (h.level (lineSegment_cover p.m)) (fun k _ => p.base_regions k)
    (fun i k _ => ⟨p.refined_cover i k,(p.piece_bounded i k).subset (p.refined_sub i k)⟩)

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
