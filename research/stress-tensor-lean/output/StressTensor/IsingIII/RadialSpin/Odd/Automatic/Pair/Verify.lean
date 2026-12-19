module

import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Pair.Main

open StressTensor.IsingIII.RadialSpin.Odd.Automatic

set_option pp.proofs true

#check @pair_segment
#check @equal_pair
#check @linear_value
#check @linear_pair
#check @quadratic_pair
#check @primary_of_pair
#print axioms pair_segment
#print axioms equal_pair
#print axioms linear_value
#print axioms linear_pair
#print axioms quadratic_pair
#print axioms primary_of_pair
