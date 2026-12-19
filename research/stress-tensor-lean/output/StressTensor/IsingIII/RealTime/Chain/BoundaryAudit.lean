module

import StressTensor.IsingIII.RealTime.Chain.Boundary

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @magnetic_vector_zero
#check @magnetic_scalar_real
#check @ext_real_tests
#check @magnetic_scalar_zero
#check @magnetic_boundary_zero

#print axioms magnetic_vector_zero
#print axioms magnetic_scalar_real
#print axioms ext_real_tests
#print axioms magnetic_scalar_zero
#print axioms magnetic_boundary_zero
