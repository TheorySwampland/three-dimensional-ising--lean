module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalBoundary
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalCover
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalValid

/-! Physical boundary conditions for the full and the adjusted
vertical cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Set Curve

variable {p : Track} {B U V : Set ℂ} {q a b : ℝ} (h : Vertical p B U V)

theorem regions (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024) :
    (h.line q hq).gate.Regions :=
  h.regions_of_valid hq (room_cover p hq hs) (h.valid hq hl hs)

theorem flex_regions (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (H : (h.line q hq).Bend a b) : ((h.line q hq).flex H).gate.Regions :=
  h.flex_regions_of_valid hq (room_cover p hq hs) H (h.flex_valid hq hl hs H)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
