module

import StressTensor.IsingIII.RadialSpin.Odd.Angular.Main

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @even_mode_induction
#check @descendant_band
#check @turn_band_of_speed
#check @primary_band
#check @even_angular

#print axioms even_mode_induction
#print axioms descendant_band
#print axioms turn_band_of_speed
#print axioms primary_band
#print axioms even_angular
