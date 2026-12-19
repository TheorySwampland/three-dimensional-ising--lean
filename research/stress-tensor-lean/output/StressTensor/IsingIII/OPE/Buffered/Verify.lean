module

import StressTensor.IsingIII.OPE.Buffered.Local
import StressTensor.IsingIII.OPE.Buffered.Test
import StressTensor.IsingIII.OPE.Buffered.Calibration
import StressTensor.IsingIII.OPE.Buffered.Boundary
import StressTensor.IsingIII.OPE.Buffered.Reading
import StressTensor.IsingIII.OPE.Buffered.Estimate
import StressTensor.IsingIII.OPE.Buffered.Plane
import StressTensor.IsingIII.OPE.Buffered.Main
import StressTensor.IsingIII.OPE.Buffered.Total
import StressTensor.IsingIII.OPE.Buffered.Extension
import StressTensor.IsingIII.OPE.Buffered.Cut
import StressTensor.IsingIII.OPE.Buffered.Exchange
import StressTensor.IsingIII.OPE.Buffered.Ordered
import StressTensor.IsingIII.OPE.Buffered.Identification
import StressTensor.IsingIII.OPE.Buffered.Direction
import StressTensor.IsingIII.OPE.Buffered.Continuity
import StressTensor.IsingIII.OPE.Buffered.Compression
import StressTensor.IsingIII.OPE.Buffered.Norm
import StressTensor.IsingIII.OPE.Buffered.EqualTime
import StressTensor.IsingIII.OPE.Buffered.Axis
import StressTensor.IsingIII.OPE.Buffered.Average
import StressTensor.IsingIII.OPE.Buffered.Angular

open StressTensor.IsingIII.OPE.Buffered

#check @uniform_projection
#print axioms uniform_projection
#check @pair_local
#print axioms pair_local
#check @error_local
#print axioms error_local
#check @project_error
#print axioms project_error
#check @test_exchange
#print axioms test_exchange
#check @test_bound
#print axioms test_bound

#check @source_fusion
#print axioms source_fusion
#check @orthogonal_bound
#print axioms orthogonal_bound
#check @shellError_sub
#print axioms shellError_sub
#check @boundary_bound
#print axioms boundary_bound

#check @magneticPair_ae
#print axioms magneticPair_ae
#check @quotient_ae
#print axioms quotient_ae
#check @remainder_ae
#print axioms remainder_ae
#check @pair_capped
#print axioms pair_capped
#check @quotient_capped
#print axioms quotient_capped
#check @remainder_capped
#print axioms remainder_capped
#check @stress_project
#print axioms stress_project
#check @project_remainder
#print axioms project_remainder

#check @uniform_projection_error
#print axioms uniform_projection_error
#check @uniform_conditional
#print axioms uniform_conditional
#check @uniform_test
#print axioms uniform_test

#check @matrix_bound
#print axioms matrix_bound
#check @uniform_matrix
#print axioms uniform_matrix
#check @plane_exterior
#print axioms plane_exterior
#check @uniform_plane
#print axioms uniform_plane

#check @dampedPair_integral
#print axioms dampedPair_integral
#check @quotient_segment
#print axioms quotient_segment
#check @remainder_segment
#print axioms remainder_segment
#check @uniform_damped
#print axioms uniform_damped
#check @tendsto_damped
#print axioms tendsto_damped

#check @heated_total
#print axioms heated_total
#check @shiftWord_support
#print axioms shiftWord_support
#check @shiftedWords_heat
#print axioms shiftedWords_heat
#check @shiftedWords_total
#print axioms shiftedWords_total
#check @vector_left_eq
#print axioms vector_left_eq
#check @vector_right_eq
#print axioms vector_right_eq
#check @extend_row
#print axioms extend_row
#check @extend_column
#print axioms extend_column
#check @extend_matrix
#print axioms extend_matrix
#check @operator_eq
#print axioms operator_eq
#check @cutVector_total
#print axioms cutVector_total
#check @operator_eq_at_cuts
#print axioms operator_eq_at_cuts
#check @extend_at_cuts
#print axioms extend_at_cuts

#check @multiplier_comm
#print axioms multiplier_comm
#check @multiplier_commute
#print axioms multiplier_commute
#check @pair_exchange
#print axioms pair_exchange
#check @orderedPair_inner
#print axioms orderedPair_inner
#check @dampedPair_neg
#print axioms dampedPair_neg

#check @minus_time
#print axioms minus_time
#check @plus_time
#print axioms plus_time
#check @left_gap
#print axioms left_gap
#check @right_gap
#print axioms right_gap
#check @dampedPair_ordered
#print axioms dampedPair_ordered
#check @minus_before
#print axioms minus_before
#check @plus_after
#print axioms plus_after
#check @ordered_orientation
#print axioms ordered_orientation

#check @exists_approach
#print axioms exists_approach
#check @eq_on_sphere
#print axioms eq_on_sphere
#check @magneticPair_joint
#print axioms magneticPair_joint
#check @magneticPair_continuous
#print axioms magneticPair_continuous
#check @segment_lipschitz
#print axioms segment_lipschitz
#check @magneticPair_local
#print axioms magneticPair_local
#check @dampedPair_joint
#print axioms dampedPair_joint
#check @dampedPair_continuous
#print axioms dampedPair_continuous

#check @finite_axis_cover
#print axioms finite_axis_cover
#check @ordered_of_distinct
#print axioms ordered_of_distinct
#check @ordered_eq_damped
#print axioms ordered_eq_damped
#check @tendsto_ordered
#print axioms tendsto_ordered
#check @exists_ordered_limit
#print axioms exists_ordered_limit
#check @matrix_on_sphere
#print axioms matrix_on_sphere

#check @integrable_on_directions
#print axioms integrable_on_directions
#check @mean_shear
#print axioms mean_shear
#check @angular_of_pair
#print axioms angular_of_pair
#check @bare_traceless
#print axioms bare_traceless
#check @uniform_angular_damped
#print axioms uniform_angular_damped
