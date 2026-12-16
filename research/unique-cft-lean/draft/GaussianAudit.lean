import UniqueCFT.Conformal.Cap.Constant
import UniqueCFT.Conformal.Sector.DiskFill
import UniqueCFT.Geometry.Sector.Transfer.Tail
import UniqueCFT.Conformal.Sector.Outward
import UniqueCFT.Conformal.Diamond.CompletedLocal
import UniqueCFT.Conformal.Diamond.ConeReading
import UniqueCFT.Conformal.Pressure.Upper.Drop
import UniqueCFT.Conformal.Strict.Result
import UniqueCFT.Conformal.Pressure.Upper.Cross
import UniqueCFT.Conformal.FiniteChain.PanelLog
import UniqueCFT.Analysis.Modular.Logarithm.Score
import UniqueCFT.Conformal.FiniteChain.Derivative
import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import UniqueCFT.Analysis.Modular.Periodic.Puncture
import UniqueCFT.Analysis.Modular.Periodic.Rigidity
import UniqueCFT.Conformal.Modular.Generation
import UniqueCFT.Conformal.Deformation.WindowStep
import UniqueCFT.Conformal.ObservationBoundSignalTensor
import UniqueCFT.Lattice.Observation.SignalGridBound
import UniqueCFT.Observation.SignalRatioAverage
import UniqueCFT.Observation.MixtureGlobal
import UniqueCFT.Observation.MixtureLimit
import UniqueCFT.Observation.MixtureLaw
import UniqueCFT.Observation.MixtureSymmetry
import UniqueCFT.Observation.GaussianShift

open UniqueCFT.Observation

#print axioms Gibbs.exists_grid_second_moment
#print axioms Gibbs.exists_grid_second_moment_volume
#print axioms Signal.Orthogonal.sum_sq_integral_meanGap_average_le
#print axioms Signal.Orthogonal.sum_sq_integral_cov_average_le_one
#print axioms Gaussian.integral_inner_mul_eq_integral_fderiv
#print axioms Gaussian.map_add_eq_densityMeasure
#print axioms Mixture.LocalExperiment.log_change_of_tensor_limsup
#print axioms Mixture.integral_density_mul_replica
#print axioms Mixture.integral_density_sub_sq_eq_tsum
#print axioms Mixture.measurePreserving_split
#print axioms Mixture.limL2Bound_zero
#print axioms Mixture.integral_replicaLaw
#print axioms Mixture.integral_mean_zero

#print axioms Mixture.rpowBound_of_amplified
#print axioms Mixture.conditional_rpowBound_of_amplified
#print axioms Mixture.hasSum_conditional_contraction
#print axioms Mixture.LocalExperiment.log_change_of_windows
#print axioms Mixture.SignalPath.step_of_window
#print axioms Spin.AlignedGrid.ChartBounds.local_log_zero_of_tensor
#print axioms Spin.AlignedGrid.Report.eventually_moments

open UniqueCFT.Modular
#print axioms periodic_rigidity
#print axioms strip_periodic_constant
#print axioms strip_real_constant
#print axioms inclusion_of_real_approx
#print axioms SmoothCore.automorphism
#print axioms SmoothCore.conjugation_image
#print axioms Logarithm.hasDerivAt_motion
#print axioms Logarithm.resValue_eq
#print axioms UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.derivative_add
#print axioms UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.entropy_add
#print axioms UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel.unit_entropy
#print axioms UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel.relative_add
#print axioms polar_of_graph_pair
#print axioms dense_common_orbit
#print axioms Logarithm.polar_eq_of_frequently_resolver
#print axioms Logarithm.power_analytic
open UniqueCFT.Entropy.PulseWord.Algebra
#print axioms FiniteChain.Corner.coefficient_eq
#print axioms FiniteChain.Corner.polar_eq_of_entropy_eq
#print axioms FiniteChain.Panel.coefficient_of_information
#print axioms FiniteChain.Panel.diagonal_eq
#print axioms spatialRepresents
#print axioms spatial_strict
#print axioms spatial_transport
#print axioms spatial_expand
#print axioms UniqueCFT.Entropy.Pressure.HST.crosses
#print axioms UniqueCFT.Entropy.Pressure.Crosses.analytic
#print axioms Logarithm.power_tangent
#print axioms Logarithm.integrable_gap_of_laplace
#print axioms Logarithm.energy_formula
#print axioms Logarithm.integrable_gap_of_bounds
#print axioms Logarithm.entropy_tendsto
#print axioms UniqueCFT.Entropy.Pressure.HST.sum_rule_of_outer
#print axioms UniqueCFT.Entropy.Pressure.HST.drop_le_minimum
#print axioms UniqueCFT.Entropy.Pressure.HST.minimum_le_drop
#print axioms nested_cyclic_dual
#print axioms nested_derivative
open UniqueCFT.Diamond
#print axioms Future.generator
#print axioms Future.probes_dense
#print axioms Future.probes_common
#print axioms Future.CompletedHeights.separating
#print axioms Future.probe_left
#print axioms Future.probe_right
#print axioms Future.CompletedHeights.local_derivative
#print axioms UniqueCFT.Geometry.Sector.Outward.raised_exhaust
#print axioms UniqueCFT.Modular.Sector.reverse_four
#print axioms UniqueCFT.Modular.Sector.outward_add
#print axioms UniqueCFT.Modular.Sector.DiskLaw.fill
#print axioms UniqueCFT.Geometry.Sector.Transfer.Panel.sector_pair_change
#print axioms UniqueCFT.Geometry.Sector.Transfer.Panel.band_half_change
#print axioms UniqueCFT.Cap.large_domain
#print axioms UniqueCFT.Cap.admits_constant
#print axioms UniqueCFT.Cap.admits_band
