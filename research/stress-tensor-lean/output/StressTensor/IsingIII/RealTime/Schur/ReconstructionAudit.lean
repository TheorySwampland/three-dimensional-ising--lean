module

import StressTensor.IsingIII.RealTime.Schur.Reconstruction

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @smoothDomain
#check @mem_smoothDomain
#check @dense_smoothDomain
#check @band_weight
#check @smooth_weight
#check @Controlled.row_sum
#check @Controlled.hasSum
#check @Controlled.project
#check @Controlled.project_row
#check @Controlled.graph
#check @Controlled.smooth
#check @Controlled.loss
#check @Controlled.reconstruct_add
#check @Controlled.reconstruct_smul
#check @Controlled.act
#check @Controlled.act_apply

#print axioms smoothDomain
#print axioms mem_smoothDomain
#print axioms dense_smoothDomain
#print axioms band_weight
#print axioms smooth_weight
#print axioms Controlled.row_sum
#print axioms Controlled.hasSum
#print axioms Controlled.project
#print axioms Controlled.project_row
#print axioms Controlled.graph
#print axioms Controlled.smooth
#print axioms Controlled.loss
#print axioms Controlled.reconstruct_add
#print axioms Controlled.reconstruct_smul
#print axioms Controlled.act
#print axioms Controlled.act_apply
