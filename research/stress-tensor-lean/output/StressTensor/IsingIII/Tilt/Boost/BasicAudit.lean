module

import StressTensor.IsingIII.Tilt.Boost.Basic
import StressTensor.IsingIII.RealTime.Lorentz.Generation
import StressTensor.IsingIII.RealTime.Continuation.Lorentz

/-! Signatures and dependencies for the entire boost path. -/

open StressTensor.IsingIII.Tilt

#check @StressTensor.IsingIII.RealTime.Lorentz.rotation_boost
#check @StressTensor.IsingIII.RealTime.Lorentz.proper_mul
#check @StressTensor.IsingIII.RealTime.Continuation.liftMatrix_mul
#check @UniqueCFT.GNS.Spectrum.SpatialRotation.inverse
#check @DifferentiableAt.fun_sum

#check @axisPath
#print axioms axisPath
#check @path
#print axioms path
#check @L_proper
#print axioms L_proper
#check @axisPath_real
#print axioms axisPath_real
#check @path_real
#print axioms path_real
#check @path_zero
#print axioms path_zero
#check @axisPath_diff
#print axioms axisPath_diff
#check @path_diff
#print axioms path_diff
