module

import StressTensor.IsingIII.RadialSpin.Odd.Strain.Main

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @linear_strain
#check @bind_strain
#check @dilation_strain
#check @dilation_charge_of_product
#check @dilation_charge

#print axioms linear_strain
#print axioms bind_strain
#print axioms dilation_strain
#print axioms dilation_charge_of_product
#print axioms dilation_charge
