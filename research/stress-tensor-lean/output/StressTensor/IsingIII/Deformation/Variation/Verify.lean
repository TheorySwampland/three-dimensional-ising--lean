module

import StressTensor.IsingIII.Deformation.Variation.Basic
import StressTensor.IsingIII.Deformation.Variation.Jacobian
import StressTensor.IsingIII.Deformation.Variation.Stretch

open StressTensor.IsingIII.Deformation.Variation

#check @Motion.smooth_time
#print axioms Motion.smooth_time
#check @Motion.tangent_deriv
#print axioms Motion.tangent_deriv
#check @Motion.jac_tangent
#print axioms Motion.jac_tangent
#check @Motion.eventually_stretch
#print axioms Motion.eventually_stretch
