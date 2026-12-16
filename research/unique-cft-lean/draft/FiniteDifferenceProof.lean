import UniqueCFT.Conformal.Deformation.Partition
import UniqueCFT.Conformal.Deformation.PartitionChart
import UniqueCFT.Conformal.Deformation.PartitionCost
import UniqueCFT.Conformal.Deformation.PartitionFull
import UniqueCFT.Conformal.Deformation.PartitionGrid
import UniqueCFT.Conformal.Deformation.PartitionOrder
import UniqueCFT.Conformal.Deformation.PartitionOverlap
import UniqueCFT.Conformal.Deformation.PartitionStage
import UniqueCFT.Conformal.Deformation.PathBounds
import UniqueCFT.Conformal.Deformation.PathComplete
import UniqueCFT.Conformal.Deformation.PathFull
import UniqueCFT.Conformal.Deformation.PathGrid
import UniqueCFT.Conformal.Deformation.PathProfile
import UniqueCFT.Conformal.ObservationBoundDensity
import UniqueCFT.Conformal.ObservationBoundDensityAligned
import UniqueCFT.Conformal.ObservationBoundDensityLimit
import UniqueCFT.Conformal.ObservationBoundDensityLocal
import UniqueCFT.Conformal.ObservationBoundDensityLogs
import UniqueCFT.Conformal.ObservationBoundDensityMask
import UniqueCFT.Conformal.ObservationBoundDensityModel
import UniqueCFT.Conformal.ObservationBoundDensityPairs
import UniqueCFT.Conformal.ObservationBoundDensityPath
import UniqueCFT.Conformal.ObservationBoundDensityRestricted
import UniqueCFT.Conformal.ObservationBoundDensityShift
import UniqueCFT.Conformal.ObservationBoundProjection
import UniqueCFT.Observation.Entropy
import UniqueCFT.Observation.Entropy.Amplification
import UniqueCFT.Observation.Entropy.Change
import UniqueCFT.Observation.Entropy.Comparison
import UniqueCFT.Observation.Entropy.Conditional
import UniqueCFT.Observation.Entropy.Deformation
import UniqueCFT.Observation.Entropy.Extension
import UniqueCFT.Observation.Entropy.ExtensionMask
import UniqueCFT.Observation.Entropy.Global
import UniqueCFT.Observation.Entropy.Holder
import UniqueCFT.Observation.Entropy.Interpolation
import UniqueCFT.Observation.Entropy.LogPower
import UniqueCFT.Observation.Entropy.Mask
import UniqueCFT.Observation.Entropy.Moment
import UniqueCFT.Observation.Entropy.Parameter
import UniqueCFT.Observation.Entropy.Patch
import UniqueCFT.Observation.Entropy.Path
import UniqueCFT.Observation.Entropy.Product
import UniqueCFT.Observation.Entropy.Projection
import UniqueCFT.Observation.Entropy.Reveal
import UniqueCFT.Observation.Entropy.Series
import UniqueCFT.Observation.Entropy.Sum
import UniqueCFT.Observation.Entropy.Tail
import UniqueCFT.Observation.Entropy.Tensor
import UniqueCFT.Observation.Entropy.TensorChange
import UniqueCFT.Observation.Entropy.Truncation
import UniqueCFT.Observation.Entropy.UpperLimit
import UniqueCFT.Observation.FiniteDifference
import UniqueCFT.Observation.FiniteDifference.Covariance
import UniqueCFT.Observation.FiniteDifference.Limit
import UniqueCFT.Observation.FiniteDifference.Mask
import UniqueCFT.Observation.FiniteDifference.Path
import UniqueCFT.Observation.FiniteDifference.Report
import UniqueCFT.Observation.FiniteDifference.ReportBound
import UniqueCFT.Observation.Likelihood
import UniqueCFT.Observation.Likelihood.Holder
import UniqueCFT.Observation.Likelihood.Truncation
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``UniqueCFT.Observation.AbsMomentBound.comp,
    ``UniqueCFT.Observation.AbsMomentBound.congr,
    ``UniqueCFT.Observation.AbsMomentBound.log_change,
    ``UniqueCFT.Observation.AbsMomentBound.log_of_factors,
    ``UniqueCFT.Observation.AbsMomentBound.log_of_inverse,
    ``UniqueCFT.Observation.AbsMomentBound.mono,
    ``UniqueCFT.Observation.AbsMomentBound.sum,
    ``UniqueCFT.Observation.ChartLogPatches.deformation,
    ``UniqueCFT.Observation.Deformation.abs_sub_rpow_radius_le,
    ``UniqueCFT.Observation.Deformation.comparable_layer,
    ``UniqueCFT.Observation.Deformation.comparable_width,
    ``UniqueCFT.Observation.Deformation.cutoff_contDiff,
    ``UniqueCFT.Observation.Deformation.cutoff_derivative_le,
    ``UniqueCFT.Observation.Deformation.cutoff_derivative_zero,
    ``UniqueCFT.Observation.Deformation.cutoff_mem,
    ``UniqueCFT.Observation.Deformation.cutoff_one,
    ``UniqueCFT.Observation.Deformation.cutoff_zero,
    ``UniqueCFT.Observation.Deformation.exists_patch_bound,
    ``UniqueCFT.Observation.Deformation.extensionFactor_mono,
    ``UniqueCFT.Observation.Deformation.extensionFactor_nonneg,
    ``UniqueCFT.Observation.Deformation.extensionFactor_succ,
    ``UniqueCFT.Observation.Deformation.four_width_le,
    ``UniqueCFT.Observation.Deformation.gridCutoff_cover,
    ``UniqueCFT.Observation.Deformation.gridCutoff_progress,
    ``UniqueCFT.Observation.Deformation.grid_progress_bound,
    ``UniqueCFT.Observation.Deformation.le_norm_of_not_cube,
    ``UniqueCFT.Observation.Deformation.mem_nearbyPatches,
    ``UniqueCFT.Observation.Deformation.nearbyPatches_card,
    ``UniqueCFT.Observation.Deformation.nearby_offset,
    ``UniqueCFT.Observation.Deformation.norm_le_of_cube,
    ``UniqueCFT.Observation.Deformation.notMem_patchPrefix,
    ``UniqueCFT.Observation.Deformation.overlapBound_ge_one,
    ``UniqueCFT.Observation.Deformation.patchBound_ge_one,
    ``UniqueCFT.Observation.Deformation.patchBound_pos,
    ``UniqueCFT.Observation.Deformation.patchCenter_mem,
    ``UniqueCFT.Observation.Deformation.patchCenter_norm_le,
    ``UniqueCFT.Observation.Deformation.patchOffset_mono,
    ``UniqueCFT.Observation.Deformation.patchPrefix_end,
    ``UniqueCFT.Observation.Deformation.patchPrefix_next,
    ``UniqueCFT.Observation.Deformation.patchPrefix_subset,
    ``UniqueCFT.Observation.Deformation.patchPrefix_zero,
    ``UniqueCFT.Observation.Deformation.patchRadius_bounds,
    ``UniqueCFT.Observation.Deformation.patchRadius_le_center,
    ``UniqueCFT.Observation.Deformation.patchTime_eq,
    ``UniqueCFT.Observation.Deformation.patchTime_exists,
    ``UniqueCFT.Observation.Deformation.patchTime_inj,
    ``UniqueCFT.Observation.Deformation.patchTime_lt,
    ``UniqueCFT.Observation.Deformation.patchTime_order,
    ``UniqueCFT.Observation.Deformation.patch_comparable,
    ``UniqueCFT.Observation.Deformation.progress_contDiff,
    ``UniqueCFT.Observation.Deformation.progress_derivative_le,
    ``UniqueCFT.Observation.Deformation.progress_insert,
    ``UniqueCFT.Observation.Deformation.progress_mem,
    ``UniqueCFT.Observation.Deformation.progress_one,
    ``UniqueCFT.Observation.Deformation.radius_difference_pos,
    ``UniqueCFT.Observation.Deformation.radius_sub_comm,
    ``UniqueCFT.Observation.Deformation.radius_triangle,
    ``UniqueCFT.Observation.Deformation.refinementCost_pos,
    ``UniqueCFT.Observation.Deformation.refinementCount_pos,
    ``UniqueCFT.Observation.Deformation.refinementThreshold_pos,
    ``UniqueCFT.Observation.Deformation.refinement_small,
    ``UniqueCFT.Observation.Deformation.stage_contDiff,
    ``UniqueCFT.Observation.Deformation.stage_cost_eq,
    ``UniqueCFT.Observation.Deformation.stage_cutoff,
    ``UniqueCFT.Observation.Deformation.stage_end,
    ``UniqueCFT.Observation.Deformation.stage_mem,
    ``UniqueCFT.Observation.Deformation.stage_radius,
    ``UniqueCFT.Observation.Deformation.stage_step,
    ``UniqueCFT.Observation.Deformation.stage_step_of_small,
    ``UniqueCFT.Observation.Deformation.stage_support,
    ``UniqueCFT.Observation.Deformation.stage_zero,
    ``UniqueCFT.Observation.Deformation.tile_center_dist,
    ``UniqueCFT.Observation.Deformation.weight_diff,
    ``UniqueCFT.Observation.Deformation.weight_self,
    ``UniqueCFT.Observation.Deformation.weight_zero,
    ``UniqueCFT.Observation.FiniteDeformation.extend,
    ``UniqueCFT.Observation.FiniteDeformation.on_ball,
    ``UniqueCFT.Observation.FullLogPatches.deformation,
    ``UniqueCFT.Observation.HasLogPath.limLogSquareBound,
    ``UniqueCFT.Observation.IsDensity.abs_expectation_le_one,
    ``UniqueCFT.Observation.IsDensity.centered_bound,
    ``UniqueCFT.Observation.IsDensity.centered_expectation,
    ``UniqueCFT.Observation.IsDensity.integrable_densityMeasure_iff,
    ``UniqueCFT.Observation.IsDensity.integral_centered_zero,
    ``UniqueCFT.Observation.IsDensity.integral_densityMeasure,
    ``UniqueCFT.Observation.IsDensity.isProbabilityMeasure,
    ``UniqueCFT.Observation.L2Bound.add,
    ``UniqueCFT.Observation.L2Bound.chain,
    ``UniqueCFT.Observation.L2Bound.comp,
    ``UniqueCFT.Observation.L2Bound.congr,
    ``UniqueCFT.Observation.L2Bound.const_mul,
    ``UniqueCFT.Observation.L2Bound.integral_eq_norm_sq,
    ``UniqueCFT.Observation.L2Bound.integral_le,
    ``UniqueCFT.Observation.L2Bound.mono,
    ``UniqueCFT.Observation.L2Bound.nonneg,
    ``UniqueCFT.Observation.L2Bound.of_comp,
    ``UniqueCFT.Observation.L2Bound.of_integral_le,
    ``UniqueCFT.Observation.L2Bound.sub,
    ``UniqueCFT.Observation.L2Bound.sum,
    ``UniqueCFT.Observation.L2Bound.zero,
    ``UniqueCFT.Observation.LimAbsMoment.replace_increment,
    ``UniqueCFT.Observation.LimL2Bound.add,
    ``UniqueCFT.Observation.LimL2Bound.chain,
    ``UniqueCFT.Observation.LimL2Bound.comp,
    ``UniqueCFT.Observation.LimL2Bound.congr,
    ``UniqueCFT.Observation.LimL2Bound.const_mul,
    ``UniqueCFT.Observation.LimL2Bound.contrast_zero,
    ``UniqueCFT.Observation.LimL2Bound.eventually,
    ``UniqueCFT.Observation.LimL2Bound.eventually_log_power,
    ``UniqueCFT.Observation.LimL2Bound.global_change,
    ``UniqueCFT.Observation.LimL2Bound.global_log_zero,
    ``UniqueCFT.Observation.LimL2Bound.local_change,
    ``UniqueCFT.Observation.LimL2Bound.log_change_of_tensors,
    ``UniqueCFT.Observation.LimL2Bound.log_density_change,
    ``UniqueCFT.Observation.LimL2Bound.log_density_change_joint,
    ``UniqueCFT.Observation.LimL2Bound.log_density_zero,
    ``UniqueCFT.Observation.LimL2Bound.mono,
    ``UniqueCFT.Observation.LimL2Bound.nonneg,
    ``UniqueCFT.Observation.LimL2Bound.of_amplified_tensors,
    ``UniqueCFT.Observation.LimL2Bound.of_comp,
    ``UniqueCFT.Observation.LimL2Bound.of_density_integral,
    ``UniqueCFT.Observation.LimL2Bound.of_eventually,
    ``UniqueCFT.Observation.LimL2Bound.of_tensor_estimates,
    ``UniqueCFT.Observation.LimL2Bound.of_tensor_limsup,
    ``UniqueCFT.Observation.LimL2Bound.patches,
    ``UniqueCFT.Observation.LimL2Bound.sub,
    ``UniqueCFT.Observation.LimL2Bound.sum,
    ``UniqueCFT.Observation.LimL2Bound.tendsto_log_power,
    ``UniqueCFT.Observation.LimL2Bound.transform,
    ``UniqueCFT.Observation.LimL2Bound.zero,
    ``UniqueCFT.Observation.LimLogDeformation.report_bound,
    ``UniqueCFT.Observation.LimLogSquareBound.eventually,
    ``UniqueCFT.Observation.LimLogSquareBound.mono,
    ``UniqueCFT.Observation.LimLogSquareBound.of_full_patches,
    ``UniqueCFT.Observation.LogMomentBound.l2Bound,
    ``UniqueCFT.Observation.LogMomentBound.mono,
    ``UniqueCFT.Observation.LogMomentBound.of_density_change,
    ``UniqueCFT.Observation.LogMomentBound.of_high_moments,
    ``UniqueCFT.Observation.LogMomentBound.pullback_of_factor,
    ``UniqueCFT.Observation.LogMomentBound.symm,
    ``UniqueCFT.Observation.LogSquareBound.integrable_log,
    ``UniqueCFT.Observation.LogSquareBound.integrable_majorant,
    ``UniqueCFT.Observation.LogSquareBound.integrable_residual,
    ``UniqueCFT.Observation.LogSquareBound.integral_majorant_le,
    ``UniqueCFT.Observation.LogSquareBound.integral_residual_le,
    ``UniqueCFT.Observation.LogSquareBound.memLp_contrast,
    ``UniqueCFT.Observation.LogSquareBound.of_l2Bound,
    ``UniqueCFT.Observation.LogSquareBound.of_memLp,
    ``UniqueCFT.Observation.LogSquareBound.of_moments,
    ``UniqueCFT.Observation.LogSquareBound.symm,
    ``UniqueCFT.Observation.Mixture.LayerPath.change,
    ``UniqueCFT.Observation.Mixture.SignalChange.mono,
    ``UniqueCFT.Observation.Mixture.SignalChange.of_embedding,
    ``UniqueCFT.Observation.Mixture.SignalChange.on_report,
    ``UniqueCFT.Observation.Mixture.WindowPath.change,
    ``UniqueCFT.Observation.Mixture.conditionalMomentDistanceSq_le_of_scaled,
    ``UniqueCFT.Observation.Mixture.conditionalTensorEstimate,
    ``UniqueCFT.Observation.Mixture.densityMeasure_eq_sum,
    ``UniqueCFT.Observation.Mixture.density_eq_exterior_of_zero,
    ``UniqueCFT.Observation.Mixture.density_eq_prod_interior,
    ``UniqueCFT.Observation.Mixture.density_reveal,
    ``UniqueCFT.Observation.Mixture.limL2Bound_log_zero,
    ``UniqueCFT.Observation.Mixture.limL2Bound_log_zero_of_amplification,
    ``UniqueCFT.Observation.Mixture.log_moment_of_reveals,
    ``UniqueCFT.Observation.Mixture.measurable_report,
    ``UniqueCFT.Observation.Mixture.measurePreserving_readProjection_density,
    ``UniqueCFT.Observation.Mixture.measurePreserving_report,
    ``UniqueCFT.Observation.Mixture.measurePreserving_report_of_pair,
    ``UniqueCFT.Observation.RpowBound.mono,
    ``UniqueCFT.Observation.RpowBound.nonneg,
    ``UniqueCFT.Observation.RpowBound.weaken_exponent,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.PairBounds.extend,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.PairBounds.finiteEstimate,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.PathBounds.pairBounds,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.PathBounds.shiftBound,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.StepBounds.pathBounds,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.chartParameter_norm,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.chartPath_connects,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.chartStage_step,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.exactMaskModel,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.localDensity_congr,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.localLog_apply,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.localMasked_isDensity,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.localReadout_restrictedSignal,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.localReadout_site,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.logs_chart,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.measurePreserving_localMasked,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.restrictedDensity_isDensity,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.restrictedDensity_zero,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.restrictedSite_ae,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.restrictedSite_zero,
    ``UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.stepBounds,
    ``UniqueCFT.Observation.Spin.AlignedGrid.M_pos,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.ExactMaskModel.boundary_contrast_eq,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.ExactMaskModel.boundary_eq,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.ExactMaskModel.contrast_eq,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.ExactMaskModel.maskModel,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.FullModel.base_bound,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.FullModel.contrast,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.FullModel.full,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.FullModel.logControl_of_shift,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.MaskModel.boundary,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.MaskModel.boundary_contrast,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.MaskModel.contrast,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.MaskModel.fullModel,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.ShiftBound.of_patches,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.density_maskedInput_univ,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.fullLog_apply,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.fullStep,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.fullStep_of_input,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.inputOn_region,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.isDensity,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.limDensity,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.limDensity_of_shifts,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.masked_isDensity,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.measurePreserving_first_noise,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.measurePreserving_maskedInput,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.measurePreserving_observation,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.shiftStep,
    ``UniqueCFT.Observation.Spin.AlignedGrid.Report.width_ratio,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chartScale_pos,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chartSize_le,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chartStage_cost,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chartStage_end,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chartStage_small,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chartStage_width,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chartWidth_le_ratio,
    ``UniqueCFT.Observation.Spin.AlignedGrid.chart_label_cases,
    ``UniqueCFT.Observation.Spin.AlignedGrid.fullPath_connects,
    ``UniqueCFT.Observation.Spin.AlignedGrid.fullSize_le,
    ``UniqueCFT.Observation.Spin.AlignedGrid.fullStage_cost,
    ``UniqueCFT.Observation.Spin.AlignedGrid.fullStage_end,
    ``UniqueCFT.Observation.Spin.AlignedGrid.fullStage_small,
    ``UniqueCFT.Observation.Spin.AlignedGrid.fullStage_step,
    ``UniqueCFT.Observation.Spin.AlignedGrid.full_label_cases,
    ``UniqueCFT.Observation.Spin.AlignedGrid.full_label_mem,
    ``UniqueCFT.Observation.Spin.AlignedGrid.layer_le,
    ``UniqueCFT.Observation.Spin.AlignedGrid.timeParameter_bound,
    ``UniqueCFT.Observation.Spin.SignalVectors.density_select,
    ``UniqueCFT.Observation.Spin.SignalVectors.density_select_layer,
    ``UniqueCFT.Observation.Spin.SignalVectors.support,
    ``UniqueCFT.Observation.Spin.TestVector.inner_select,
    ``UniqueCFT.Observation.Spin.full_contrast_of_select,
    ``UniqueCFT.Observation.Spin.limDensity_of_profiles,
    ``UniqueCFT.Observation.Spin.measurable_pattern,
    ``UniqueCFT.Observation.Spin.measurePreserving_pattern,
    ``UniqueCFT.Observation.Spin.measurePreserving_report,
    ``UniqueCFT.Observation.Spin.measurePreserving_report_of_noise,
    ``UniqueCFT.Observation.Spin.patchProfile_last,
    ``UniqueCFT.Observation.Spin.patchProfile_measurable,
    ``UniqueCFT.Observation.Spin.patchProfile_memLp,
    ``UniqueCFT.Observation.Spin.patchProfile_same,
    ``UniqueCFT.Observation.StableMask.density_select,
    ``UniqueCFT.Observation.StableMask.inner_select,
    ``UniqueCFT.Observation.StableMask.linear_density_select,
    ``UniqueCFT.Observation.StableMask.signal_eq_of_support,
    ``UniqueCFT.Observation.Tiling.MaskedLog.Agreement.contrast_eq,
    ``UniqueCFT.Observation.Tiling.MaskedLog.Agreement.screeningError_eq,
    ``UniqueCFT.Observation.Tiling.MaskedLog.Deformation.of_patches,
    ``UniqueCFT.Observation.Tiling.MaskedLog.Deformation.report_bound,
    ``UniqueCFT.Observation.Tiling.MaskedLog.FiniteEstimate.extend,
    ``UniqueCFT.Observation.Tiling.MaskedLog.chartParameters_card,
    ``UniqueCFT.Observation.Tiling.MaskedLog.fullParameters_card,
    ``UniqueCFT.Observation.Tiling.MaskedLog.screening_of_local,
    ``UniqueCFT.Observation.abs_log_pow_le,
    ``UniqueCFT.Observation.abs_sub_le_log,
    ``UniqueCFT.Observation.chart_parameter_budget,
    ``UniqueCFT.Observation.densityMeasure_prod,
    ``UniqueCFT.Observation.eventually_factorial_series_lt,
    ``UniqueCFT.Observation.eventually_factorial_series_lt_of_limsup,
    ``UniqueCFT.Observation.eventually_hasSum_lt,
    ``UniqueCFT.Observation.eventually_likelihood_difference_holder,
    ``UniqueCFT.Observation.eventually_likelihood_difference_of_paths,
    ``UniqueCFT.Observation.eventually_likelihood_difference_quotient,
    ``UniqueCFT.Observation.factorial_term_le_of_scaled,
    ``UniqueCFT.Observation.finiteLaw_singleton,
    ``UniqueCFT.Observation.full_parameter_budget,
    ``UniqueCFT.Observation.integral_geometric_mean,
    ``UniqueCFT.Observation.integral_ratio_error_eq_entropy,
    ``UniqueCFT.Observation.integral_residual_eq_entropy,
    ``UniqueCFT.Observation.integral_sub_sq_le_of_rpowBound,
    ``UniqueCFT.Observation.isDensity_prod,
    ``UniqueCFT.Observation.jeffreys_bound,
    ``UniqueCFT.Observation.jeffreys_le_log_square,
    ``UniqueCFT.Observation.likelihood_difference_holder,
    ``UniqueCFT.Observation.likelihood_difference_le,
    ``UniqueCFT.Observation.likelihood_difference_of_l2Bound,
    ``UniqueCFT.Observation.likelihood_difference_quotient,
    ``UniqueCFT.Observation.likelihood_increment_le,
    ``UniqueCFT.Observation.likelihood_quotient_covariance,
    ``UniqueCFT.Observation.localMoment_nonneg,
    ``UniqueCFT.Observation.logBoxCost_nonneg,
    ``UniqueCFT.Observation.logCovariance_eq_covariance,
    ``UniqueCFT.Observation.logCovariance_sub,
    ``UniqueCFT.Observation.logMomentFactor_nonneg,
    ``UniqueCFT.Observation.logResidual_add_reverse,
    ``UniqueCFT.Observation.logResidual_eq_ratio,
    ``UniqueCFT.Observation.logResidual_le_log_square,
    ``UniqueCFT.Observation.logResidual_nonneg,
    ``UniqueCFT.Observation.log_increment_le_rpow_of_le,
    ``UniqueCFT.Observation.log_lipschitz_on_box,
    ``UniqueCFT.Observation.measurePreserving_densityMeasure,
    ``UniqueCFT.Observation.measurePreserving_densityMeasure_prod,
    ``UniqueCFT.Observation.parameter_diameter,
    ``UniqueCFT.Observation.patchConstant_nonneg,
    ``UniqueCFT.Observation.patchRadius_ge_one,
    ``UniqueCFT.Observation.sum_patchRadius,
    ``UniqueCFT.Observation.weighted_log_power_le,
    ``UniqueCFT.Observation.weighted_log_square_le]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports and {decls.size} declarations."
