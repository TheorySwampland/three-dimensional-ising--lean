import UniqueCFT.Field.MomentDeterminationCriterion
import UniqueCFT.Field.CharacteristicCosine
import UniqueCFT.Conformal.Characteristic
import UniqueCFT.Observation.MaskFrame
import UniqueCFT.Observation.MaskLogWitness
import UniqueCFT.Observation.MaskMirrorMixture

import UniqueCFT.Conformal.ObservationBoundChartLog
import UniqueCFT.Conformal.ObservationBoundChartRead
import UniqueCFT.Conformal.ObservationBoundChartProjection
import UniqueCFT.Observation.MaskMirrorLaw
import UniqueCFT.Observation.MaskSpaceJoint
import UniqueCFT.Lattice.Even.WickReadoutBound

import UniqueCFT.Conformal.Deformation.PathSpatial

import UniqueCFT.Conformal.Deformation.PhysicalInput
import UniqueCFT.Lattice.Planar.Seam
import UniqueCFT.Lattice.Planar.Propagation
import UniqueCFT.Lattice.Planar.FiniteSeam
import UniqueCFT.Lattice.Planar.Tail
import UniqueCFT.Geometry.Pulse.SliceCausal
import UniqueCFT.Geometry.Pulse.ArmSlice
import UniqueCFT.Lattice.Planar.LocalSplit
import UniqueCFT.Entropy.Pulse.Reversal.ExtensionPath

/-! Dependency audit of the field-law, Ward, observation and planar reductions. -/

#print axioms UniqueCFT.field_law_ext_of_marginals
#print axioms UniqueCFT.field_law_ext_of_compact_characteristic
#print axioms UniqueCFT.law_eq_of_nonneg_compact_even_moments
#print axioms UniqueCFT.law_eq_of_nonneg_compact_cosine
#print axioms UniqueCFT.positive_laplace_convergence_iff_exists_full
#print axioms UniqueCFT.CharacteristicTimeWard.smeared
#print axioms UniqueCFT.Observation.likelihood_difference_telescope
#print axioms UniqueCFT.Observation.specialDenom_recenter
#print axioms UniqueCFT.Observation.localFrame_orthogonal
#print axioms UniqueCFT.Observation.specialMap_recenter
#print axioms UniqueCFT.Observation.Tiling.MaskedLog.gridWitness
#print axioms UniqueCFT.Observation.Tiling.MaskedLog.exists_controlledTable
#print axioms UniqueCFT.Observation.Tiling.MaskedContrast.chart_even
#print axioms UniqueCFT.Observation.Tiling.MaskedContrast.chart_odd

#print axioms UniqueCFT.Observation.Tiling.jointFamily_stable
#print axioms UniqueCFT.Observation.Tiling.MaskedContrast.chart_odd_joint_law
#print axioms UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.readsLocal
#print axioms UniqueCFT.Sampling.spinMomentDensity_wick
#print axioms UniqueCFT.Sampling.spinMomentDensity_majorant
#print axioms UniqueCFT.Sampling.readout_prod_sq_bound
#print axioms UniqueCFT.Sampling.tendsto_sampled_moment
#print axioms UniqueCFT.Observation.Tiling.tendsto_sampledChartKernel
#print axioms UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.inner_localReadout
#print axioms UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.tendsto_tensorError
#print axioms UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.local_log_zero
#print axioms UniqueCFT.Observation.splitWindow
#print axioms UniqueCFT.Observation.Deformation.patch_integral_scaled
#print axioms UniqueCFT.Observation.Deformation.boxExperiment_spatial
#print axioms UniqueCFT.Observation.Deformation.SpatialPath.box_spatial
#print axioms UniqueCFT.Observation.Deformation.SpatialPath.box_input_pairing
#print axioms UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.chartInput_ae
#print axioms UniqueCFT.Entropy.Planar.NestedRecords.factor
#print axioms UniqueCFT.Entropy.Planar.NestedRecords.fixedTest
#print axioms UniqueCFT.Entropy.Planar.Correction.mem_of_small
#print axioms UniqueCFT.Entropy.Planar.readings_mem_of_generation
#print axioms UniqueCFT.Entropy.Planar.Reference.intersect_real
#print axioms UniqueCFT.Entropy.Planar.Reference.project
#print axioms UniqueCFT.Entropy.Planar.Correction.recover
#print axioms UniqueCFT.Entropy.Planar.Records.remove
#print axioms UniqueCFT.Entropy.Planar.Records.seamRecords
#print axioms UniqueCFT.Entropy.Planar.Records.circleCover_of_limit
#print axioms UniqueCFT.Entropy.Planar.Records.develop_local_curve
#print axioms UniqueCFT.Entropy.Planar.Records.frame_local_curve
#print axioms UniqueCFT.Entropy.Planar.Records.propagates
#print axioms UniqueCFT.Geometry.Pulse.Slice.compact_causal
#print axioms UniqueCFT.Entropy.Planar.Records.finite_seam
#print axioms UniqueCFT.Geometry.Pulse.capSurface_bound
#print axioms UniqueCFT.Geometry.Pulse.exists_slice_cap
#print axioms UniqueCFT.StripWindow.Germ.Exhausts.localize
#print axioms UniqueCFT.Coupling.localGerm_away
#print axioms UniqueCFT.Entropy.Planar.Patch.tail
#print axioms UniqueCFT.Entropy.Planar.Patch.tail_complex
#print axioms UniqueCFT.Entropy.PulseWord.Path.Straight.reverse
#print axioms UniqueCFT.Entropy.PulseWord.Path.exists_straight_extension
#print axioms UniqueCFT.Entropy.Planar.Correction.entry_adapted
#print axioms UniqueCFT.Entropy.Planar.MinimalCorner.units
#print axioms UniqueCFT.Entropy.Planar.SplitRows.minimal
#print axioms UniqueCFT.Entropy.Planar.SplitRows.split
#print axioms UniqueCFT.Entropy.Planar.Correction.joint_annihilator
#print axioms UniqueCFT.Entropy.Planar.Correction.split_of_projection
#print axioms UniqueCFT.Entropy.Planar.product_corner
#print axioms UniqueCFT.Entropy.Planar.exists_split_weight
#print axioms UniqueCFT.Entropy.Planar.SplitGeometry.split
#print axioms UniqueCFT.Entropy.Planar.Records.localSplit
