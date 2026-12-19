module

import StressTensor.IsingIII.RadialSpin.Odd.Reading.Main

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @magnet_cube
#check @stress_cube
#check @mixed_moment
#check @magnet_moment
#check @stress_magnet_moment
#print axioms magnet_cube
#print axioms stress_cube
#print axioms mixed_moment
#print axioms magnet_moment
#print axioms stress_magnet_moment
