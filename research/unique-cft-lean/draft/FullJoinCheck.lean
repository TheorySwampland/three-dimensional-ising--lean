import UniqueCFT.Field.Coupling.Local
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Set
open scoped Topology ContDiff
#check HasCompactSupport.of_support_subset_isCompact
#check HasCompactSupport.of_support_subset
#check HasCompactSupport.intro
#check ContDiffAt.congr_of_eventuallyEq
#check ContDiff.contDiffAt
#check ContDiffOn.congr
#check notMem_tsupport_iff_eventuallyEq
#check notMem_tsupport_iff
#check tsupport_subset_iff
#check IsClosed.closure_subset_iff
#check subset_tsupport
#check Set.support_indicator
#check HasCompactSupport.toSchwartzMap
#check Metric.thickening_union
#check Metric.isOpen_thickening
#check Set.image_union
#check Measurable.add
#check SmoothBumpCovering.toSmoothPartitionOfUnity
#check exists_contDiff_one_near_of_isClosed
#check exists_contDiff_one_near_of_isCompact
#check exists_contDiff_one_near_of_isCompact_of_isOpen
#check exists_contDiff_one_near_of_isClosed
