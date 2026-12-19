module

import StressTensor.IsingIII.RealTime.Oscillation.Field.Derivative

open StressTensor.IsingIII.RealTime.PointMatrix

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.PointMatrix.project_preserves
#check @StressTensor.IsingIII.RealTime.PointMatrix.direction_preserves
#check @StressTensor.IsingIII.RealTime.PointMatrix.direction_mem
#check @StressTensor.IsingIII.RealTime.PointMatrix.direction_bound
#check @StressTensor.IsingIII.RealTime.PointMatrix.direction_smooth
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_generator
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_energy
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_direction
#check @StressTensor.IsingIII.RealTime.PointMatrix.field_real_direction

#print axioms StressTensor.IsingIII.RealTime.PointMatrix.project_preserves
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.direction_preserves
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.direction_mem
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.direction_bound
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.direction_smooth
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_generator
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_energy
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_direction
#print axioms StressTensor.IsingIII.RealTime.PointMatrix.field_real_direction
