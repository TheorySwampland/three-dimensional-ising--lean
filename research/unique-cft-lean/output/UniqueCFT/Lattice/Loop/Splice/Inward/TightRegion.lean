module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Region
public import UniqueCFT.Lattice.Loop.Splice.Inward.TightBoundary

/-! The trimmed ends have the same ambient bounds, and the level
sets used in selecting the transverse guard are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Narrow Curve Bornology

variable (p : Track) {a b : ℝ}

theorem tight_piece_record (i : Bool) (k : ℕ) :
    CurveCover (frontier (p.tightPlan.piece i k)) ∧ IsBounded (p.tightPlan.piece i k) := by
  refine ⟨?_,(p.piece_record i k).2.subset (p.tightPiece_sub i k)⟩
  change CurveCover (frontier (p.tightPiece i k))
  rw [tightPiece]
  split
  · exact p.tight_cover i
  exact (p.finger_record i).1

theorem tight_regions (h : p.tightPlan.Valid) : p.tightPlan.gate.Regions :=
  h.regions (p.addition_cover false) (p.addition_cover true)
    (p.center_cover.frontier_diff p.hole_cover) p.hole_cover p.level_axis
    (fun k _ => p.base_record k) (fun i k _ => p.tight_piece_record i k)

theorem tight_flex_regions (H : p.tightPlan.Bend a b) (h : (p.tightPlan.flex H).Valid) :
    (p.tightPlan.flex H).gate.Regions :=
  h.regions (p.addition_cover false) (p.addition_cover true)
    (p.center_cover.frontier_diff p.hole_cover) p.hole_cover (H.level p.level_axis)
    (fun k _ => p.base_record k) (fun i k _ => p.tight_piece_record i k)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
