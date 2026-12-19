module

import StressTensor.IsingIII.RadialSpin.Odd.OrientationMode.Main

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @signed_mirror_add
#check @signed_mirror_sub
#check @primary_of_inverted_conserved
#print axioms signed_mirror_add
#print axioms signed_mirror_sub
#print axioms primary_of_inverted_conserved
