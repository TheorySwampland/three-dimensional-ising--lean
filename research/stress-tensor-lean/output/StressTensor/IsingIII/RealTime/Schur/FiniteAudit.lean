module

import StressTensor.IsingIII.RealTime.Schur.Finite

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @kernel_bilinear
#check @entry
#check @rectangular
#check @finite

#print axioms kernel_bilinear
#print axioms entry
#print axioms rectangular
#print axioms finite
