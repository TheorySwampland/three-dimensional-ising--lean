module

import StressTensor.IsingIII.RealTime.Schur.Bilinear

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @weight_one_le
#check @bilinear
#check @unweight
#check @bilinear_sum

#print axioms weight_one_le
#print axioms bilinear
#print axioms unweight
#print axioms bilinear_sum
