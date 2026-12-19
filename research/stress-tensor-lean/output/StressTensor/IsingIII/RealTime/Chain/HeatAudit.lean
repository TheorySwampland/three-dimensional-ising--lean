module

import StressTensor.IsingIII.RealTime.Chain.Heat

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @magnetic_reflect_zero
#check @magnetic_reflect
#check @magnetic_shell_continuous
#check @magnetic_continuous
#check @magnetic_hermitian
#check @magnetic_adjoint
#check @magnetic_shorten
#check @magnetic_compatible

#print axioms magnetic_reflect_zero
#print axioms magnetic_reflect
#print axioms magnetic_shell_continuous
#print axioms magnetic_continuous
#print axioms magnetic_hermitian
#print axioms magnetic_adjoint
#print axioms magnetic_shorten
#print axioms magnetic_compatible
