module

import StressTensor.IsingIII.RealTime.Schur.Closure

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @Controlled.closable
#check @Controlled.closed
#check @Controlled.core
#check @Controlled.closure_dense
#check @Controlled.closure_row
#check @Controlled.closure_sum
#check @Controlled.closure_apply
#check @Controlled.closure_graph_iff
#check @Controlled.closure_pairing
#check @Controlled.closure_symmetric
#check @Controlled.closedGraph
#check @Controlled.closedGraph_closed
#check @Controlled.pair_mem_iff
#check @Controlled.smooth_pair
#check @Controlled.preserve_of_core
#check @Controlled.preserve_of_commutes
#check @Controlled.preserve_of_limit
#check @Controlled.closure_commutes

#print axioms Controlled.closable
#print axioms Controlled.closed
#print axioms Controlled.core
#print axioms Controlled.closure_dense
#print axioms Controlled.closure_row
#print axioms Controlled.closure_sum
#print axioms Controlled.closure_apply
#print axioms Controlled.closure_graph_iff
#print axioms Controlled.closure_pairing
#print axioms Controlled.closure_symmetric
#print axioms Controlled.closedGraph
#print axioms Controlled.closedGraph_closed
#print axioms Controlled.pair_mem_iff
#print axioms Controlled.smooth_pair
#print axioms Controlled.preserve_of_core
#print axioms Controlled.preserve_of_commutes
#print axioms Controlled.preserve_of_limit
#print axioms Controlled.closure_commutes
