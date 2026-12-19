module

import StressTensor.IsingIII.RadialSpin.Intrinsic.Assembly.Main

open StressTensor.IsingIII.RadialSpin.Intrinsic

set_option pp.proofs true

#check @polarization_of_single
#check @assemble_rotate_pair
#check @conserved_of_entries

#print axioms polarization_of_single
#print axioms assemble_rotate_pair
#print axioms conserved_of_entries
