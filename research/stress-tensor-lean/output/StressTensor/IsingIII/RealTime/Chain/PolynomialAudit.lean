module

import StressTensor.IsingIII.RealTime.Chain.Polynomial

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @polynomial_span
#check @polynomial_smooth
#check @polynomial_translate
#check @magnetic_extends
#check @magnetic_product
#check @magnetic_vacuum
#check @magnetic_wightman

#print axioms polynomial_span
#print axioms polynomial_smooth
#print axioms polynomial_translate
#print axioms magnetic_extends
#print axioms magnetic_product
#print axioms magnetic_vacuum
#print axioms magnetic_wightman
