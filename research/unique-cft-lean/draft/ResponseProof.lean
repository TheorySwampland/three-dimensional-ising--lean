import UniqueCFT.Lattice.Report.Response.Bit
import UniqueCFT.Lattice.Report.Response.Block.Absolute
import UniqueCFT.Lattice.Report.Response.Block.Allowed
import UniqueCFT.Lattice.Report.Response.Block.Bound
import UniqueCFT.Lattice.Report.Response.Block.Cost
import UniqueCFT.Lattice.Report.Response.Block.Defect
import UniqueCFT.Lattice.Report.Response.Block.Gain
import UniqueCFT.Lattice.Report.Response.Block.Mass
import UniqueCFT.Lattice.Report.Response.Block.Mean
import UniqueCFT.Lattice.Report.Response.Block.Noise
import UniqueCFT.Lattice.Report.Response.Block.Pair
import UniqueCFT.Lattice.Report.Response.Block.Panel
import UniqueCFT.Lattice.Report.Response.Block.Power
import UniqueCFT.Lattice.Report.Response.Block.Proof
import UniqueCFT.Lattice.Report.Response.Block.Reading
import UniqueCFT.Lattice.Report.Response.Block.Residual
import UniqueCFT.Lattice.Report.Response.Block.Row
import UniqueCFT.Lattice.Report.Response.Block.Sample
import UniqueCFT.Lattice.Report.Response.Block.Shell
import UniqueCFT.Lattice.Report.Response.Block.Table
import UniqueCFT.Lattice.Report.Response.Block.Target
import UniqueCFT.Lattice.Report.Response.Block.Unit
import UniqueCFT.Lattice.Report.Response.Block.Window
import UniqueCFT.Lattice.Report.Response.Calibration
import UniqueCFT.Lattice.Report.Response.Channel
import UniqueCFT.Lattice.Report.Response.Compact
import UniqueCFT.Lattice.Report.Response.Direction
import UniqueCFT.Lattice.Report.Response.Double
import UniqueCFT.Lattice.Report.Response.Invariant
import UniqueCFT.Lattice.Report.Response.Limit
import UniqueCFT.Lattice.Report.Response.Prediction
import UniqueCFT.Lattice.Report.Response.PredictionBound
import UniqueCFT.Lattice.Report.Response.Principal
import UniqueCFT.Lattice.Report.Response.Profile
import UniqueCFT.Lattice.Report.Response.Projection
import UniqueCFT.Lattice.Report.Response.Regular
import UniqueCFT.Lattice.Report.Response.Remote
import UniqueCFT.Lattice.Report.Response.Sensor
import UniqueCFT.Lattice.Report.Response.Stability
import UniqueCFT.Lattice.Report.Response.Term
import UniqueCFT.Lattice.Report.Response.Window
import UniqueCFT.Lattice.Report.Seam.Agreement
import UniqueCFT.Lattice.Report.Seam.Cell
import UniqueCFT.Lattice.Report.Seam.Cover
import UniqueCFT.Lattice.Report.Seam.Deep
import UniqueCFT.Lattice.Report.Seam.Face
import UniqueCFT.Lattice.Report.Seam.Safety
import UniqueCFT.Lattice.Report.Seam.Strip
import UniqueCFT.Lattice.Report.Seam.Terminal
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
    ``UniqueCFT.Report.Allowed.mass_error,
    ``UniqueCFT.Report.Allowed.reading_eq,
    ``UniqueCFT.Report.Allowed.reading_neg,
    ``UniqueCFT.Report.Allowed.reportAt,
    ``UniqueCFT.Report.Formula.effective_error,
    ``UniqueCFT.Report.Formula.mass_change,
    ``UniqueCFT.Report.Formula.mean_change,
    ``UniqueCFT.Report.Protocol.window_error,
    ``UniqueCFT.Report.Protocol.window_square,
    ``UniqueCFT.Report.Response.Block.Parameter.defect_bound,
    ``UniqueCFT.Report.Response.Block.Parameter.exponent_le,
    ``UniqueCFT.Report.Response.Block.Parameter.exponent_pos,
    ``UniqueCFT.Report.Response.Block.Parameter.noise_bound,
    ``UniqueCFT.Report.Response.Block.Parameter.normalized,
    ``UniqueCFT.Report.Response.Block.Parameter.residual_sample,
    ``UniqueCFT.Report.Response.Block.Parameter.row,
    ``UniqueCFT.Report.Response.Block.Parameter.rowConstant_pos,
    ``UniqueCFT.Report.Response.Block.Parameter.sample_bound,
    ``UniqueCFT.Report.Response.Block.Parameter.sample_raw,
    ``UniqueCFT.Report.Response.Block.Parameter.tableConstant_nonneg,
    ``UniqueCFT.Report.Response.Block.Parameter.table_bound,
    ``UniqueCFT.Report.Response.Block.Parameter.windowConstant_nonneg,
    ``UniqueCFT.Report.Response.Block.ReportAt.change,
    ``UniqueCFT.Report.Response.Block.ReportAt.factor_sq,
    ``UniqueCFT.Report.Response.Block.ReportAt.positive,
    ``UniqueCFT.Report.Response.Block.abs_change,
    ``UniqueCFT.Report.Response.Block.abs_of_square,
    ``UniqueCFT.Report.Response.Block.axial_pos,
    ``UniqueCFT.Report.Response.Block.card_bound,
    ``UniqueCFT.Report.Response.Block.cell_card,
    ``UniqueCFT.Report.Response.Block.cell_subset,
    ``UniqueCFT.Report.Response.Block.charge_gain,
    ``UniqueCFT.Report.Response.Block.charge_nonneg,
    ``UniqueCFT.Report.Response.Block.charge_short,
    ``UniqueCFT.Report.Response.Block.coarseFactor_pos,
    ``UniqueCFT.Report.Response.Block.coarseFactor_sq,
    ``UniqueCFT.Report.Response.Block.coefficient_bound,
    ``UniqueCFT.Report.Response.Block.coordinate_mean,
    ``UniqueCFT.Report.Response.Block.defect_local,
    ``UniqueCFT.Report.Response.Block.defect_split,
    ``UniqueCFT.Report.Response.Block.error_local,
    ``UniqueCFT.Report.Response.Block.eventual_margin,
    ``UniqueCFT.Report.Response.Block.exists_axial,
    ``UniqueCFT.Report.Response.Block.exists_parameter,
    ``UniqueCFT.Report.Response.Block.exists_window_bound,
    ``UniqueCFT.Report.Response.Block.far_pair,
    ``UniqueCFT.Report.Response.Block.fiber_size,
    ``UniqueCFT.Report.Response.Block.field_eq,
    ``UniqueCFT.Report.Response.Block.field_local,
    ``UniqueCFT.Report.Response.Block.field_second,
    ``UniqueCFT.Report.Response.Block.halfRadius_le,
    ``UniqueCFT.Report.Response.Block.mean_abs_sq,
    ``UniqueCFT.Report.Response.Block.mean_centered,
    ``UniqueCFT.Report.Response.Block.mean_local,
    ``UniqueCFT.Report.Response.Block.mean_second,
    ``UniqueCFT.Report.Response.Block.mean_unit,
    ``UniqueCFT.Report.Response.Block.meshError_local,
    ``UniqueCFT.Report.Response.Block.meshError_second,
    ``UniqueCFT.Report.Response.Block.near_pair,
    ``UniqueCFT.Report.Response.Block.noise_mean,
    ``UniqueCFT.Report.Response.Block.noise_pair,
    ``UniqueCFT.Report.Response.Block.noise_reads,
    ``UniqueCFT.Report.Response.Block.noise_second,
    ``UniqueCFT.Report.Response.Block.normalized_rate,
    ``UniqueCFT.Report.Response.Block.owner_eq,
    ``UniqueCFT.Report.Response.Block.owner_mem,
    ``UniqueCFT.Report.Response.Block.pairConstant_pos,
    ``UniqueCFT.Report.Response.Block.pair_cost,
    ``UniqueCFT.Report.Response.Block.panel_of_inside,
    ``UniqueCFT.Report.Response.Block.panel_subset,
    ``UniqueCFT.Report.Response.Block.panel_sum,
    ``UniqueCFT.Report.Response.Block.parameter,
    ``UniqueCFT.Report.Response.Block.reading_local,
    ``UniqueCFT.Report.Response.Block.reading_second,
    ``UniqueCFT.Report.Response.Block.residualBound_pos,
    ``UniqueCFT.Report.Response.Block.residual_apply,
    ``UniqueCFT.Report.Response.Block.residual_centered,
    ``UniqueCFT.Report.Response.Block.residual_local,
    ``UniqueCFT.Report.Response.Block.residual_second,
    ``UniqueCFT.Report.Response.Block.residual_zero,
    ``UniqueCFT.Report.Response.Block.row_susceptibility,
    ``UniqueCFT.Report.Response.Block.sample_local,
    ``UniqueCFT.Report.Response.Block.sample_mean,
    ``UniqueCFT.Report.Response.Block.sample_residual,
    ``UniqueCFT.Report.Response.Block.sample_second,
    ``UniqueCFT.Report.Response.Block.site_close,
    ``UniqueCFT.Report.Response.Block.slope_gain,
    ``UniqueCFT.Report.Response.Block.sqrt_le_power,
    ``UniqueCFT.Report.Response.Block.square_add_bound,
    ``UniqueCFT.Report.Response.Block.sum_charge,
    ``UniqueCFT.Report.Response.Block.sum_shells,
    ``UniqueCFT.Report.Response.Block.table_at_spin,
    ``UniqueCFT.Report.Response.Block.table_error,
    ``UniqueCFT.Report.Response.Block.table_local,
    ``UniqueCFT.Report.Response.Block.target_bound,
    ``UniqueCFT.Report.Response.Block.target_field,
    ``UniqueCFT.Report.Response.Block.target_local,
    ``UniqueCFT.Report.Response.Block.target_second,
    ``UniqueCFT.Report.Response.Block.test_lipschitz,
    ``UniqueCFT.Report.Response.Block.translated_cell,
    ``UniqueCFT.Report.Response.Block.unit_bound,
    ``UniqueCFT.Report.Response.Block.weightError_le,
    ``UniqueCFT.Report.Response.Block.weight_le,
    ``UniqueCFT.Report.Response.Block.weighted_mesh_second,
    ``UniqueCFT.Report.Response.Calibrated.change,
    ``UniqueCFT.Report.Response.Calibrated.profile_error_bound,
    ``UniqueCFT.Report.Response.Calibrated.restrict,
    ``UniqueCFT.Report.Response.Calibrated.stable,
    ``UniqueCFT.Report.Response.Calibrated.upper,
    ``UniqueCFT.Report.Response.Calibrated.window,
    ``UniqueCFT.Report.Response.Magnetic.calibrated,
    ``UniqueCFT.Report.Response.Magnetic.constant,
    ``UniqueCFT.Report.Response.Magnetic.critical_shift,
    ``UniqueCFT.Report.Response.Magnetic.critical_tendsto,
    ``UniqueCFT.Report.Response.Magnetic.principal,
    ``UniqueCFT.Report.Response.Magnetic.regular_bit,
    ``UniqueCFT.Report.Response.Magnetic.reversal,
    ``UniqueCFT.Report.Response.Magnetic.shift,
    ``UniqueCFT.Report.Response.Magnetic.tendsto,
    ``UniqueCFT.Report.Response.Magnetic.unique,
    ``UniqueCFT.Report.Response.Magnetic.zero_of_even,
    ``UniqueCFT.Report.Response.Principal.double,
    ``UniqueCFT.Report.Response.Principal.predicted_zero,
    ``UniqueCFT.Report.Response.Principal.ratio_estimate,
    ``UniqueCFT.Report.Response.Principal.tendsto,
    ``UniqueCFT.Report.Response.Principal.zero,
    ``UniqueCFT.Report.Response.arm_anti,
    ``UniqueCFT.Report.Response.arm_pos,
    ``UniqueCFT.Report.Response.arm_sq,
    ``UniqueCFT.Report.Response.bit_mass,
    ``UniqueCFT.Report.Response.bit_mass_dist,
    ``UniqueCFT.Report.Response.centered_local,
    ``UniqueCFT.Report.Response.centered_mean,
    ``UniqueCFT.Report.Response.centered_test,
    ``UniqueCFT.Report.Response.central_prediction,
    ``UniqueCFT.Report.Response.correlation_pos,
    ``UniqueCFT.Report.Response.covariance_centered,
    ``UniqueCFT.Report.Response.covariance_comm,
    ``UniqueCFT.Report.Response.covariance_shift,
    ``UniqueCFT.Report.Response.exists_direction_bound,
    ``UniqueCFT.Report.Response.exists_inner_bound,
    ``UniqueCFT.Report.Response.exists_magnetic,
    ``UniqueCFT.Report.Response.exists_outer_bound,
    ``UniqueCFT.Report.Response.exists_ratio_bound,
    ``UniqueCFT.Report.Response.exists_regular_bit,
    ``UniqueCFT.Report.Response.exists_sensor,
    ``UniqueCFT.Report.Response.functional_of_bounded,
    ``UniqueCFT.Report.Response.functional_of_limits,
    ``UniqueCFT.Report.Response.gain_pos,
    ``UniqueCFT.Report.Response.gain_sq,
    ``UniqueCFT.Report.Response.kernel_analytic,
    ``UniqueCFT.Report.Response.kernel_continuous,
    ``UniqueCFT.Report.Response.kernel_lipschitz,
    ``UniqueCFT.Report.Response.normalization_bounds,
    ``UniqueCFT.Report.Response.output_local,
    ``UniqueCFT.Report.Response.output_together,
    ``UniqueCFT.Report.Response.outside_core,
    ``UniqueCFT.Report.Response.positive_profile,
    ``UniqueCFT.Report.Response.positive_window,
    ``UniqueCFT.Report.Response.prediction_both,
    ``UniqueCFT.Report.Response.prediction_inner,
    ``UniqueCFT.Report.Response.prediction_local,
    ``UniqueCFT.Report.Response.prediction_mean,
    ``UniqueCFT.Report.Response.prediction_outer,
    ``UniqueCFT.Report.Response.prediction_pair,
    ``UniqueCFT.Report.Response.prediction_test,
    ``UniqueCFT.Report.Response.profile_bound,
    ``UniqueCFT.Report.Response.profile_error,
    ``UniqueCFT.Report.Response.profile_lipschitz,
    ``UniqueCFT.Report.Response.ratio_reversal,
    ``UniqueCFT.Report.Response.ratio_shift,
    ``UniqueCFT.Report.Response.sensor_flip,
    ``UniqueCFT.Report.Response.sensor_mass,
    ``UniqueCFT.Report.Response.sensor_mean,
    ``UniqueCFT.Report.Response.sensor_regular,
    ``UniqueCFT.Report.Response.sensor_support,
    ``UniqueCFT.Report.Response.shell_subset_box,
    ``UniqueCFT.Report.Response.size_nonneg,
    ``UniqueCFT.Report.Response.size_sign,
    ``UniqueCFT.Report.Response.spin_abs,
    ``UniqueCFT.Report.Response.spin_local,
    ``UniqueCFT.Report.Response.stable_together,
    ``UniqueCFT.Report.Response.tendsto_relative_shift,
    ``UniqueCFT.Report.Response.window_local,
    ``UniqueCFT.Report.Response.window_mass,
    ``UniqueCFT.Report.Response.window_second,
    ``UniqueCFT.Report.Response.window_sum,
    ``UniqueCFT.Report.Response.window_support,
    ``UniqueCFT.Report.Seam.adjacent_cells,
    ``UniqueCFT.Report.Seam.cell_bounds,
    ``UniqueCFT.Report.Seam.cell_disjoint,
    ``UniqueCFT.Report.Seam.cell_inner,
    ``UniqueCFT.Report.Seam.cell_outer,
    ``UniqueCFT.Report.Seam.cell_radius,
    ``UniqueCFT.Report.Seam.cell_ring,
    ``UniqueCFT.Report.Seam.cell_unique,
    ``UniqueCFT.Report.Seam.compareOn,
    ``UniqueCFT.Report.Seam.core_subset_cell,
    ``UniqueCFT.Report.Seam.cover,
    ``UniqueCFT.Report.Seam.deep_boundary,
    ``UniqueCFT.Report.Seam.deep_or_wall,
    ``UniqueCFT.Report.Seam.disjoint_cover,
    ``UniqueCFT.Report.Seam.disjoint_ring,
    ``UniqueCFT.Report.Seam.exists_cell,
    ``UniqueCFT.Report.Seam.factors_pin,
    ``UniqueCFT.Report.Seam.in_strip,
    ``UniqueCFT.Report.Seam.inner_bound,
    ``UniqueCFT.Report.Seam.labels_bound,
    ``UniqueCFT.Report.Seam.mem_cell,
    ``UniqueCFT.Report.Seam.nearest_on_face,
    ``UniqueCFT.Report.Seam.outer_bound,
    ``UniqueCFT.Report.Seam.pin_subset,
    ``UniqueCFT.Report.Seam.radius_mul,
    ``UniqueCFT.Report.Seam.safe.mem,
    ``UniqueCFT.Report.Seam.safe.near,
    ``UniqueCFT.Report.Seam.safe.reduce,
    ``UniqueCFT.Report.Seam.separates_deep,
    ``UniqueCFT.Report.Seam.shell_norm,
    ``UniqueCFT.Report.Seam.shell_seam,
    ``UniqueCFT.Report.Seam.strip_diameter,
    ``UniqueCFT.Report.Seam.terminal]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports and {decls.size} declarations."
