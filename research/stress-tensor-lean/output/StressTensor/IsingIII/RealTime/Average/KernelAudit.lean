module

import StressTensor.IsingIII.RealTime.Average.Kernel

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Average.radius
#check @Average.radius_pos
#check @Average.radius_tendsto
#check @Average.bump
#check @Average.kernel
#check @Average.kernel_smooth
#check @Average.kernel_compact
#check @Average.kernel_nonneg
#check @Average.kernel_even
#check @Average.kernel_mass
#check @Average.kernel_support
#check @Average.kernel_shrinks
#check @Average.kernel_integral
#check @Average.regularize
#check @Average.regularize_bound
#check @Average.regularize_adjoint
#check @Average.regularize_selfAdjoint
#check @Average.regularize_smooth
#check @Average.strong
#check @Average.strong_adjoint

#print axioms Average.radius
#print axioms Average.radius_pos
#print axioms Average.radius_tendsto
#print axioms Average.bump
#print axioms Average.kernel
#print axioms Average.kernel_smooth
#print axioms Average.kernel_compact
#print axioms Average.kernel_nonneg
#print axioms Average.kernel_even
#print axioms Average.kernel_mass
#print axioms Average.kernel_support
#print axioms Average.kernel_shrinks
#print axioms Average.kernel_integral
#print axioms Average.regularize
#print axioms Average.regularize_bound
#print axioms Average.regularize_adjoint
#print axioms Average.regularize_selfAdjoint
#print axioms Average.regularize_smooth
#print axioms Average.strong
#print axioms Average.strong_adjoint
