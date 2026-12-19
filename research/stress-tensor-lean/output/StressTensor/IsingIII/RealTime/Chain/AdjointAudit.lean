module

import StressTensor.IsingIII.RealTime.Chain.Adjoint

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @operator_core
#check @magnetic_essential
#check @magnetic_operator_adjoint
#check @magnetic_selfAdjoint

#print axioms operator_core
#print axioms magnetic_essential
#print axioms magnetic_operator_adjoint
#print axioms magnetic_selfAdjoint
