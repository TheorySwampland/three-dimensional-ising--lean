module

import StressTensor.IsingIII.RealTime.Schur.Vacuum

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @SymmetricGraph.graph
#check @SymmetricGraph.of_operator
#check @SymmetricGraph.operator_approx
#check @Controlled.symmetricGraph
#check @Controlled.simultaneous
#check @Controlled.vacuum
#check @Controlled.vacuum_approx

#print axioms SymmetricGraph.graph
#print axioms SymmetricGraph.of_operator
#print axioms SymmetricGraph.operator_approx
#print axioms Controlled.symmetricGraph
#print axioms Controlled.simultaneous
#print axioms Controlled.vacuum
#print axioms Controlled.vacuum_approx
