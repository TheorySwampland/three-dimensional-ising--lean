module

import StressTensor.IsingIII.RealTime.Chain.Shift

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @magnetic_vector_translate
#check @magnetic_scalar_translate
#check @magnetic_scalar_shift
#check @magnetic_boundary

#print axioms magnetic_vector_translate
#print axioms magnetic_scalar_translate
#print axioms magnetic_scalar_shift
#print axioms magnetic_boundary
