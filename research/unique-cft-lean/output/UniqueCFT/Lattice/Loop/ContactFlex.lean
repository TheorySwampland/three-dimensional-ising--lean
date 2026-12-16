module

public import UniqueCFT.Lattice.Loop.ContactRefinedRegion
public import UniqueCFT.Lattice.Curve.Flex

/-! The channel width may vary independently of the two guard levels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set

def trimmed (p : Board) (c : ℝ) : Curve.LineCut :=
  {p.tightRail with hole := p.hole ∩ {z | |side p.m z| < c}}

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
