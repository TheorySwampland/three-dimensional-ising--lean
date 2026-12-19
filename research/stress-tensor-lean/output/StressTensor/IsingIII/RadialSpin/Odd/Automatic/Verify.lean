module

import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Main

open StressTensor.IsingIII.RadialSpin.Odd
open StressTensor.IsingIII.RadialSpin.Odd.Automatic

set_option pp.proofs true

#check @linear_zero
#check @density_equation
#check @homogeneous_equation
#check @linear_rigidity
#check @quadratic_rigidity
#check @primary_of_conserved
#print axioms linear_zero
#print axioms density_equation
#print axioms homogeneous_equation
#print axioms linear_rigidity
#print axioms quadratic_rigidity
#print axioms primary_of_conserved
