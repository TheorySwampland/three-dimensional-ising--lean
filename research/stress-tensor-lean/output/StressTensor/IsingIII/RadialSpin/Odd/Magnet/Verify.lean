module

import StressTensor.IsingIII.RadialSpin.Odd.Magnet.Main

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @unit_odd
#print magnet
#check @magnet_probes
#check @magnet_facts
#check @magnet_ne_zero
#check @magnet_norm_sq
#check @magnet_pair

#print axioms unit_odd
#print axioms magnet
#print axioms magnet_probes
#print axioms magnet_facts
#print axioms magnet_ne_zero
#print axioms magnet_norm_sq
#print axioms magnet_pair
