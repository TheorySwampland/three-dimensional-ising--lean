module

import StressTensor.IsingIII.RadialSpin.Odd.Balance.Main

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @moment_zero_test
#check @rotation_zero_test
#check @flux_integrable
#check @moment_sub
#check @rotation_sub
#check @moment_sum
#check @rotation_sum

#print axioms moment_zero_test
#print axioms rotation_zero_test
#print axioms flux_integrable
#print axioms moment_sub
#print axioms rotation_sub
#print axioms moment_sum
#print axioms rotation_sum

#check @moment_zero
#check @coordinate_moment
#check @rotation_zero

#print axioms moment_zero
#print axioms coordinate_moment
#print axioms rotation_zero
