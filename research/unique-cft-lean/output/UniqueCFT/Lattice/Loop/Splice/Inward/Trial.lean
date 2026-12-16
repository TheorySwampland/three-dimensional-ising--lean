module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Locality

/-! The concrete inward contact satisfies every geometric condition
for the second vertical opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set

theorem vertical (p : Track) : Vertical p p.core (p.flank false) (p.flank true) where
  left := p.flank_disjoint false
  right := p.flank_disjoint true
  gap := disjoint_left.mpr fun z hz hw =>
    (show 0 < -z.re from hw.2.1).not_ge (neg_nonpos.mpr hz.2.1.le)
  base_curve := p.core_cover
  left_curve := p.flank_cover false
  right_curve := p.flank_cover true
  bound _ := p.trial_bound
  locality := p.trial_locality
  inlet _ hz := hz.2.1
  outlet _ hz := neg_pos.mp hz.2.1
  activity := p.flank_activity

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
