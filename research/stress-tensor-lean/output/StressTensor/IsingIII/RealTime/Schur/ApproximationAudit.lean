module

import StressTensor.IsingIII.RealTime.Schur.Approximation

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @SymmetricGraph.Affiliated
#check @SymmetricGraph.scaled_affiliated
#check @SymmetricGraph.project_commutes
#check @SymmetricGraph.entry_mem
#check @SymmetricGraph.entry_star
#check @SymmetricGraph.cut
#check @SymmetricGraph.cut_mem
#check @SymmetricGraph.cut_apply
#check @SymmetricGraph.cut_star_apply
#check @SymmetricGraph.cut_limit
#check @SymmetricGraph.cut_star_limit
#check @SymmetricGraph.approx
#check @SymmetricGraph.approx_mem
#check @SymmetricGraph.approx_selfAdjoint
#check @SymmetricGraph.approx_limit
#check @SymmetricGraph.localSpace

#print axioms SymmetricGraph.Affiliated
#print axioms SymmetricGraph.scaled_affiliated
#print axioms SymmetricGraph.project_commutes
#print axioms SymmetricGraph.entry_mem
#print axioms SymmetricGraph.entry_star
#print axioms SymmetricGraph.cut
#print axioms SymmetricGraph.cut_mem
#print axioms SymmetricGraph.cut_apply
#print axioms SymmetricGraph.cut_star_apply
#print axioms SymmetricGraph.cut_limit
#print axioms SymmetricGraph.cut_star_limit
#print axioms SymmetricGraph.approx
#print axioms SymmetricGraph.approx_mem
#print axioms SymmetricGraph.approx_selfAdjoint
#print axioms SymmetricGraph.approx_limit
#print axioms SymmetricGraph.localSpace
