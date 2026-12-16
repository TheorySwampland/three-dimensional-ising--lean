import UniqueCFT.Lattice.Loop.ContactChart
import UniqueCFT.Lattice.Loop.Splice.Inward.Grow
import UniqueCFT.Lattice.Loop.Splice.Inward.TightRegion
import UniqueCFT.Analysis.Rigidity.Newton.Outer
import UniqueCFT.Analysis.Rigidity.Newton.SectorEscape
import UniqueCFT.Analysis.Rigidity.Newton.InterpolationBound

open UniqueCFT.Entropy.Sweep
open UniqueCFT.Rigidity.Newton

#print axioms ArcLoop.exists_chart
#print axioms Splice.Inward.Track.vertical
#print axioms Splice.Inward.Track.tight_flex_regions
#print axioms Splice.Inward.Track.grow
#print axioms Splice.Inward.Track.tight_grow
#print axioms Regular.map_track
#print axioms Regular.map_lip
#print axioms Data.Scale.outer
#print axioms Sector.Data.escape
