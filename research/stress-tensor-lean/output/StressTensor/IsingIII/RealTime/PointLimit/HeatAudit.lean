module

import StressTensor.IsingIII.RealTime.PointLimit.Heat

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.PointLimit.heat_zero
#check @StressTensor.IsingIII.RealTime.PointLimit.heat_positive
#check @StressTensor.IsingIII.RealTime.PointLimit.heat_sub
#check @StressTensor.IsingIII.RealTime.PointLimit.average
#check @StressTensor.IsingIII.RealTime.PointLimit.heat_apply
#check @StressTensor.IsingIII.RealTime.PointLimit.heat_average

#print axioms StressTensor.IsingIII.RealTime.PointLimit.heat_zero
#print axioms StressTensor.IsingIII.RealTime.PointLimit.heat_positive
#print axioms StressTensor.IsingIII.RealTime.PointLimit.heat_sub
#print axioms StressTensor.IsingIII.RealTime.PointLimit.average
#print axioms StressTensor.IsingIII.RealTime.PointLimit.heat_apply
#print axioms StressTensor.IsingIII.RealTime.PointLimit.heat_average
