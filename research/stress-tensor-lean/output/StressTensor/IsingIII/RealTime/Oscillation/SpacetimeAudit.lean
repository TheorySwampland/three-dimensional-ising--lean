module

import StressTensor.IsingIII.RealTime.Oscillation.Spacetime

open StressTensor.IsingIII.RealTime.Oscillation

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Oscillation.decayCost
#check @StressTensor.IsingIII.RealTime.Oscillation.decayCost_nonneg
#check @StressTensor.IsingIII.RealTime.Oscillation.bound_nonneg
#check @StressTensor.IsingIII.RealTime.Oscillation.slice_block
#check @StressTensor.IsingIII.RealTime.Oscillation.spacetime_bound
#check @StressTensor.IsingIII.RealTime.Oscillation.spacetime_growth

#print axioms StressTensor.IsingIII.RealTime.Oscillation.decayCost
#print axioms StressTensor.IsingIII.RealTime.Oscillation.decayCost_nonneg
#print axioms StressTensor.IsingIII.RealTime.Oscillation.bound_nonneg
#print axioms StressTensor.IsingIII.RealTime.Oscillation.slice_block
#print axioms StressTensor.IsingIII.RealTime.Oscillation.spacetime_bound
#print axioms StressTensor.IsingIII.RealTime.Oscillation.spacetime_growth
