module

import StressTensor.IsingIII.RealTime.Average.Basic

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Average.family
#check @Average.integrable
#check @Average.op
#check @Average.op_apply
#check @Average.estimate
#check @Average.bound
#check @Average.matrix
#check @Average.adjoint
#check @Average.selfAdjoint
#check @Average.mem_commutant
#check @Average.mem
#check @Average.orbit
#check @Average.orbit_continuous
#check @Average.orbit_zero
#check @Average.convolution
#check @Average.at_zero
#check @Average.translate

#print axioms Average.family
#print axioms Average.integrable
#print axioms Average.op
#print axioms Average.op_apply
#print axioms Average.estimate
#print axioms Average.bound
#print axioms Average.matrix
#print axioms Average.adjoint
#print axioms Average.selfAdjoint
#print axioms Average.mem_commutant
#print axioms Average.mem
#print axioms Average.orbit
#print axioms Average.orbit_continuous
#print axioms Average.orbit_zero
#print axioms Average.convolution
#print axioms Average.at_zero
#print axioms Average.translate
