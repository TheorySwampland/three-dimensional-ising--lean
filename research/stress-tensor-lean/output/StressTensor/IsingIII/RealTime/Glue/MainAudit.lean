module

import StressTensor.IsingIII.RealTime.Glue.Main

open StressTensor.IsingIII.RealTime.Glue

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Glue.continuation
#check @StressTensor.IsingIII.RealTime.Glue.agrees
#check @StressTensor.IsingIII.RealTime.Glue.parameter_unique
#check @StressTensor.IsingIII.RealTime.Glue.Boundary.first
#check @StressTensor.IsingIII.RealTime.Glue.Boundary.second
#check @StressTensor.IsingIII.RealTime.Glue.Boundary.joint_at
#check @StressTensor.IsingIII.RealTime.Glue.Boundary.joint
#check @StressTensor.IsingIII.RealTime.Glue.Boundary.eq_off_axis
#check @StressTensor.IsingIII.RealTime.Glue.extend

#print axioms StressTensor.IsingIII.RealTime.Glue.continuation
#print axioms StressTensor.IsingIII.RealTime.Glue.agrees
#print axioms StressTensor.IsingIII.RealTime.Glue.parameter_unique
#print axioms StressTensor.IsingIII.RealTime.Glue.Boundary.first
#print axioms StressTensor.IsingIII.RealTime.Glue.Boundary.second
#print axioms StressTensor.IsingIII.RealTime.Glue.Boundary.joint_at
#print axioms StressTensor.IsingIII.RealTime.Glue.Boundary.joint
#print axioms StressTensor.IsingIII.RealTime.Glue.Boundary.eq_off_axis
#print axioms StressTensor.IsingIII.RealTime.Glue.extend
