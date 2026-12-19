module

import StressTensor.IsingIII.RealTime.Chain.Recognition

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @field_heat_limit
#check @magneticMatrix_hermitian
#check @magnetic_prepend
#check @magnetic_word
#check @magnetic_moment

#print axioms field_heat_limit
#print axioms magneticMatrix_hermitian
#print axioms magnetic_prepend
#print axioms magnetic_word
#print axioms magnetic_moment
