module

import StressTensor.IsingIII.RealTime.Average.Norm

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Average.conjugate
#check @Average.conjugate_apply
#check @Average.conjugate_zero
#check @Average.derivative_apply
#check @Average.norm_lipschitz
#check @Average.norm_derivative
#check @Average.norm_smooth
#check @Average.norm_regularize
#check @Average.op_integral
#check @Average.norm_tendsto
#check @Average.norm_tendsto_op

#print axioms Average.conjugate
#print axioms Average.conjugate_apply
#print axioms Average.conjugate_zero
#print axioms Average.derivative_apply
#print axioms Average.norm_lipschitz
#print axioms Average.norm_derivative
#print axioms Average.norm_smooth
#print axioms Average.norm_regularize
#print axioms Average.op_integral
#print axioms Average.norm_tendsto
#print axioms Average.norm_tendsto_op
