module

import StressTensor.IsingIII.RealTime.Schur.Block

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @Controlled.mk
#check @reconstruct
#check @rowOp
#check @colOp
#check @growth_comm
#check @Controlled.apply_bound
#check @Controlled.col_bound
#check @Controlled.row_bound
#check @Controlled.row_norm
#check @Controlled.col_norm
#check @Controlled.row_operator
#check @Controlled.col_operator
#check @Controlled.row_apply
#check @Controlled.col_apply
#check @Controlled.row_absolute
#check @Controlled.row_mem
#check @Controlled.column
#check @Controlled.block_eq
#check @Controlled.weighted_rows
#check @Controlled.sum_of_weight
#check @Controlled.project_of_weight
#check @Controlled.weighted_output

#print axioms Controlled.mk
#print axioms reconstruct
#print axioms rowOp
#print axioms colOp
#print axioms growth_comm
#print axioms Controlled.apply_bound
#print axioms Controlled.col_bound
#print axioms Controlled.row_bound
#print axioms Controlled.row_norm
#print axioms Controlled.col_norm
#print axioms Controlled.row_operator
#print axioms Controlled.col_operator
#print axioms Controlled.row_apply
#print axioms Controlled.col_apply
#print axioms Controlled.row_absolute
#print axioms Controlled.row_mem
#print axioms Controlled.column
#print axioms Controlled.block_eq
#print axioms Controlled.weighted_rows
#print axioms Controlled.sum_of_weight
#print axioms Controlled.project_of_weight
#print axioms Controlled.weighted_output
