module

import StressTensor.IsingIII.RealTime.Average.Limit

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Average.regularize_positive
#check @Average.smoothLimit_kernel
#check @Average.smoothLimit
#check @Average.smoothLimit_pairing
#check @Average.smoothLimit_distribution

#print axioms Average.regularize_positive
#print axioms Average.smoothLimit_kernel
#print axioms Average.smoothLimit
#print axioms Average.smoothLimit_pairing
#print axioms Average.smoothLimit_distribution
