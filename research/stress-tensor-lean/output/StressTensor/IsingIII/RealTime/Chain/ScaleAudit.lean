module

import StressTensor.IsingIII.RealTime.Chain.Scale

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @magnetic_scale
#check @magneticCost
#check @magneticCost_pos
#check @magnetic_shell_bound
#check @magnetic_bound
#check @magnetic_small

#print axioms magnetic_scale
#print axioms magneticCost
#print axioms magneticCost_pos
#print axioms magnetic_shell_bound
#print axioms magnetic_bound
#print axioms magnetic_small
