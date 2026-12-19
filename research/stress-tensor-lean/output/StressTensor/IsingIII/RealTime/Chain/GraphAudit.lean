module

import StressTensor.IsingIII.RealTime.Chain.Graph

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @pair_mem_polynomial
#check @pair_mem_smooth
#check @graph_le_iff
#check @graph_preserved_iff
#check @magnetic_graph
#check @magnetic_graph_iff
#check @magnetic_smooth_graph
#check @magnetic_affiliated

#print axioms pair_mem_polynomial
#print axioms pair_mem_smooth
#print axioms graph_le_iff
#print axioms graph_preserved_iff
#print axioms magnetic_graph
#print axioms magnetic_graph_iff
#print axioms magnetic_smooth_graph
#print axioms magnetic_affiliated
