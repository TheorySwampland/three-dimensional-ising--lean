module

import StressTensor.IsingIII.OPE.Buffered.Local
import StressTensor.IsingIII.OPE.Buffered.Test
import StressTensor.IsingIII.OPE.Buffered.Calibration
import StressTensor.IsingIII.OPE.Buffered.Boundary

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
