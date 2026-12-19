module

import StressTensor.IsingIII.OPE.Buffered.Local
import StressTensor.IsingIII.OPE.Buffered.Test
import StressTensor.IsingIII.OPE.Buffered.Calibration
import StressTensor.IsingIII.OPE.Buffered.Boundary
import StressTensor.IsingIII.OPE.Buffered.Reading
import StressTensor.IsingIII.OPE.Buffered.Estimate
import StressTensor.IsingIII.OPE.Buffered.Plane
import StressTensor.IsingIII.OPE.Buffered.Main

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
