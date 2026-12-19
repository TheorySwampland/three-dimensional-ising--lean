module

import StressTensor.IsingIII.RealTime.Chain.Euclidean

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @letter
#check @euclidean
#check @letter_eq
#check @euclidean_eq
#check @euclidean_kernel

#print axioms letter
#print axioms euclidean
#print axioms letter_eq
#print axioms euclidean_eq
#print axioms euclidean_kernel
