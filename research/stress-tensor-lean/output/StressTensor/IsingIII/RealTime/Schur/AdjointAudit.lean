module

import StressTensor.IsingIII.RealTime.Schur.Adjoint

open StressTensor.IsingIII.RealTime.Schur

set_option pp.proofs true

#check @adjointBlock
#check @Controlled.adjoint
#check @Controlled.matrix_bound
#check @Controlled.matrix_absolute
#check @Controlled.matrix_summable
#check @Controlled.inner_right
#check @Controlled.inner_left
#check @Controlled.pairing
#check @Controlled.symmetric
#check @Controlled.op
#check @Controlled.op_apply
#check @Controlled.op_dense
#check @Controlled.formal_adjoint
#check @Controlled.adjoint_pair
#check @Controlled.op_symmetric

#print axioms adjointBlock
#print axioms Controlled.adjoint
#print axioms Controlled.matrix_bound
#print axioms Controlled.matrix_absolute
#print axioms Controlled.matrix_summable
#print axioms Controlled.inner_right
#print axioms Controlled.inner_left
#print axioms Controlled.pairing
#print axioms Controlled.symmetric
#print axioms Controlled.op
#print axioms Controlled.op_apply
#print axioms Controlled.op_dense
#print axioms Controlled.formal_adjoint
#print axioms Controlled.adjoint_pair
#print axioms Controlled.op_symmetric
