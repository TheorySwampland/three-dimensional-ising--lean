module

import StressTensor.IsingIII.RadialSpin.Pseudo.Color.Main

open StressTensor.IsingIII.RadialSpin.Pseudo

set_option pp.proofs true

#check @parity_of_wide
#check @nonzero_annulus
#check @zero_of_matrix

#print axioms parity_of_wide
#print axioms nonzero_annulus
#print axioms zero_of_matrix
