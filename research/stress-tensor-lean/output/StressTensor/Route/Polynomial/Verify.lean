import StressTensor.Route.Polynomial.Weight
import StressTensor.Route.Polynomial.Face
import StressTensor.Route.Polynomial.Chamber
import StressTensor.Route.Polynomial.Sandwich
import StressTensor.Route.Polynomial.Regular.Displacement
import StressTensor.Route.Polynomial.Regular.Pairing

open StressTensor.Route
open StressTensor.Route.Polynomial

#print axioms eventually_expansion
#print axioms exists_poly
#print axioms Y_mul_Y_mem
#print axioms exists_bond_poly
#print axioms expansion
#print axioms weight_good
#print axioms extend_localSpin
#print axioms tendsto_box_local
#print axioms tendsto_pair_local
#print axioms tendsto_J_pair
#print axioms tendsto_Jface_pair
#print axioms grid_origin_sq
#print axioms grid_horizontal_sq
#print axioms grid_vertical_sq
#print axioms grid_AD_BC
#print axioms neg_Jface_pos
#print axioms neg_Jface_zero
#print axioms InfiniteGood.nonneg
#print axioms InfiniteGood.sq_le
#print axioms InfiniteGood.pair_sq_le
#print axioms InfiniteGood.affine_square
#print axioms orbitReading_eq
#print axioms orbitReading_squares
#print axioms orbitAverage_squares
#print axioms orbitReading_recenter
#print axioms orbitReading_all
#print axioms orbitAverage_all
#print axioms field_limit
#print axioms grid_error
#print axioms readout_limit
#print axioms tendstoInMeasure_prod_of_ae
#print axioms l1_limit_of_square_bound
#print axioms tendstoInMeasure_integral_of_square_bound
#print axioms StressTensor.Orbit.measurable_regular
#print axioms StressTensor.Orbit.measurable_smooth
#print axioms StressTensor.Orbit.regular_limit
#print axioms StressTensor.Orbit.seedWeight_nonneg
#print axioms StressTensor.Orbit.seedWeight_bound
#print axioms StressTensor.Orbit.seedWeight_integrable
#print axioms StressTensor.Orbit.seedWeight_mass
#print axioms StressTensor.Orbit.integral_bump_displacement
#print axioms StressTensor.Orbit.readout_displacement
#print axioms StressTensor.Orbit.paired_displacement
#print axioms StressTensor.Orbit.measurable_placed_shift
#print axioms StressTensor.Orbit.abs_placed_le
#print axioms StressTensor.Orbit.regular_eq_integral_placed
#print axioms memLp_square_bound
#print axioms simultaneous_subsequence
#print axioms tendstoInMeasure_apply
#print axioms tendstoInMeasure_prod
#print axioms tendstoInMeasure_sum
#print axioms tendstoInMeasure_pow
#print axioms l1_limit_of_eventual_square_bound
#print axioms weighted_limit
