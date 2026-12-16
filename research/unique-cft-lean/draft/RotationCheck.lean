import UniqueCFT.Observation.ConcentrationMoment
import UniqueCFT.Lattice.Observation.ContactWindow
import UniqueCFT.Lattice.Observation.Estimate
import UniqueCFT.Lattice.Observation.HitLaw
import UniqueCFT.Lattice.Observation.Coordinate
import UniqueCFT.Lattice.Observation.Matched
import UniqueCFT.Conformal.ObservationBoundRangeAligned
import UniqueCFT.Conformal.Deformation.InputReport
import UniqueCFT.Conformal.Deformation.InputStage
import UniqueCFT.Conformal.ObservationBoundReduction
import UniqueCFT.Conformal.Deformation.PathStage
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean UniqueCFT UniqueCFT.Observation in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge import: {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``Gaussian.rotation_preserving,
    ``Gaussian.convex_difference_le,
    ``Gaussian.convex_centered_le,
    ``Gaussian.exp_difference_le,
    ``Gaussian.exp_centered_le,
    ``Gaussian.squareExpBound_centered,
    ``Gaussian.squareExpBound_of_gradient,
    ``SquareExpBound.fourth,
    ``SquareExpBound.localize,
    ``weighted_square_exp,
    ``Gaussian.moments_energy,
    ``Gaussian.moments_localEnergy,
    ``Gaussian.moments_of_gradients,
    ``Signal.Orthogonal.moments_of_covariance,
    ``Signal.Orthogonal.moments_of_localization,
    ``Erasure.integral_test_le,
    ``Erasure.DataMoments.mass_le,
    ``Erasure.Experiment.integral_model_full_eq,
    ``Erasure.Experiment.tilt_moments,
    ``Erasure.Experiment.estimates_of_moments,
    ``Erasure.Experiment.Estimates.event_le_erased,
    ``Erasure.Experiment.Estimates.erased_le_event,
    ``Erasure.Experiment.Estimates.erased_le_mass,
    ``Erasure.Experiment.Estimates.hit_le_mass,
    ``Erasure.Experiment.Estimates.hit_le_cost,
    ``Gibbs.posterior_eq,
    ``Gibbs.abs_cov_le,
    ``Gibbs.grid_moments,
    ``Gibbs.window_bound_of_dose,
    ``Gibbs.window_bound_of_relative,
    ``Gibbs.WindowBound.moments,
    ``Gibbs.WindowBound.truncated,
    ``Gibbs.WindowBound.localized_moments,
    ``Gibbs.LocalReadout.terminal,
    ``Gibbs.LocalReadout.real_field,
    ``Gibbs.local_estimates_field,
    ``Erasure.hit_le_covarianceMass,
    ``Erasure.volume_fourth_le,
    ``Erasure.exists_volume_fourth,
    ``Erasure.average_le_induced,
    ``Erasure.exists_window_volume_fourth,
    ``Erasure.hit_le_window,
    ``Erasure.pinned_logRatio_le,
    ``Erasure.meanGap_eq_hit,
    ``Erasure.sum_sq_hit_le,
    ``Erasure.sum_sq_hit_conditional,
    ``Gibbs.ArrayGeometry.readout,
    ``Gibbs.ArrayGeometry.pinned_moments,
    ``Gibbs.ArrayGeometry.estimates,
    ``Overlap.WindowEmbedding.contract,
    ``Gibbs.arrayGeometry_contract,
    ``Gibbs.updated_contract,
    ``Gibbs.map_updated_contract,
    ``Gibbs.inputLaw_split,
    ``Gibbs.arrayFieldLaw_split,
    ``Gibbs.arrayFieldLaw_contract,
    ``Gibbs.LocalReport.of_split,
    ``Gibbs.LocalReport.of_cut,
    ``Gibbs.LocalReport.of_matched,
    ``Gibbs.LocalReport.of_coordinates,
    ``Gibbs.arrayFieldLaw_inclusion,
    ``SpatialCut.inclusion,
    ``Gibbs.LocalReport.of_spatial,
    ``Gibbs.LocalReport.of_spatialRange,
    ``Spin.specialMap_distance_le,
    ``Spin.SignalVectors.spatialRange_cube,
    ``Spin.time_preimage,
    ``Spin.SignalVectors.pairedInput,
    ``Spin.SignalVectors.dose_ge,
    ``Spin.imageDose_bounds,
    ``Spin.tendsto_doseFactor,
    ``Spin.eventually_doseFactor,
    ``Spin.SignalVectors.dose_scaled_upper,
    ``Spin.SignalVectors.dose_scaled_lower,
    ``Spin.linear_boxArray_eq,
    ``Spin.SignalVectors.boxArray,
    ``Spin.AlignedGrid.ChartBounds.dose_square_lower,
    ``Spin.AlignedGrid.ChartBounds.dose_square_upper,
    ``Spin.AlignedGrid.eventually_bandScale,
    ``Spin.AlignedGrid.ChartBounds.band_inverse,
    ``Spin.AlignedGrid.ChartBounds.band_input_close,
    ``Spin.AlignedGrid.Report.boxArray_cell_zero,
    ``Spin.AlignedGrid.Report.boxArray_window_zero,
    ``Spin.AlignedGrid.Report.windowBand,
    ``Spin.AlignedGrid.exists_domain_decay,
    ``Spin.AlignedGrid.exists_band_decay,
    ``Deformation.SpatialPath.site_ae,
    ``Deformation.SpatialPath.embed_linear,
    ``Deformation.SpatialPath.connects,
    ``Deformation.SpatialPath.part_eq,
    ``Deformation.SpatialPath.split_model,
    ``Deformation.SpatialPath.split_input,
    ``Deformation.SpatialPath.step_of_cut,
    ``Deformation.PatchStep.input_step,
    ``Deformation.PatchStep.zero_input,
    ``Deformation.PatchStep.last_input,
    ``Deformation.PatchStep.input_cover,
    ``Deformation.RegularStage.constant,
    ``Deformation.StageBound.with_regular,
    ``Deformation.SpatialPath.input_reports,
    ``Spin.AlignedGrid.fullStage_const,
    ``Spin.AlignedGrid.ChartBounds.chartStage_const,
    ``Spin.exists_screening,
    ``Deformation.SpatialPath.step_of_stage]
  for decl in decls do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Confirmed {env.allImportedModuleNames.size} imports and {decls.size} declarations."
