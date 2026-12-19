module

import StressTensor.IsingIII.Deformation.Variation.Basic
import StressTensor.IsingIII.Deformation.Variation.Jacobian
import StressTensor.IsingIII.Deformation.Variation.Stretch
import StressTensor.IsingIII.Deformation.Variation.Path.Trajectory
import StressTensor.IsingIII.Deformation.Variation.Path.Regular
import StressTensor.IsingIII.Deformation.Variation.Flow
import StressTensor.IsingIII.Deformation.Variation.Mean
import StressTensor.IsingIII.Deformation.Variation.Linear
import StressTensor.IsingIII.Deformation.Variation.Expectation

open StressTensor.IsingIII.Deformation.Variation

#check @Motion.smooth_time
#print axioms Motion.smooth_time
#check @Motion.tangent_deriv
#print axioms Motion.tangent_deriv
#check @Motion.jac_tangent
#print axioms Motion.jac_tangent
#check @Motion.eventually_stretch
#print axioms Motion.eventually_stretch

#check @Path.trajectory
#print axioms Path.trajectory
#check @Path.regular
#print axioms Path.regular
#check @exists_motion
#print axioms exists_motion

#check @linearize
#print axioms linearize
#check @differentiable_expectation
#print axioms differentiable_expectation
#check @mean_response
#print axioms mean_response
