import UniqueCFT.Conformal.ObservationBoundSpace
import UniqueCFT.Conformal.ObservationBoundDose
open MeasureTheory UniqueCFT.Observation QFTInfra.Foundation
variable {I : Type} (F : SpatialFamily (volume : Measure (Point 2)) I)
#check F.span.subtypeₗᵢ
#synth MeasurableSpace F.span
#synth BorelSpace F.span
#check LinearIsometry.inner_map_map
#check Submodule.subtypeₗᵢ
#check MemLp.toLp_congr
#check Lp.ext
#check Lp.memLp
#check MeasureTheory.Lp.memLp
#check LinearIsometry.norm_map
#check L2.inner_def
