module

import StressTensor.IsingIII.RadialSpin.Main

open StressTensor.IsingIII.RadialSpin

set_option pp.proofs true

#check @Multiplet.mk
#check @Multiplet.smul
#check @Multiplet.ext
#check @Multiplet.face_ne_zero
#check @proportional
#check @exists_nonzero_multiplet
#check @exists_unique_multiplet_line

#print data
#print Single
#print Mixed
#print ShellIntegral
#print MarkedPairing
#check @stress_inner
#check @mixed_of_represents
#check @Mixed.single
#check @integral_of_represents
#check @ShellIntegral.marked
#check @exists_realized_multiplet
#check @exists_common_multiplet
#check @Single.unique
#check @exists_unique_common_multiplet
#check @exists_unique_stress_multiplet

#print axioms Multiplet
#print axioms Multiplet.smul
#print axioms Multiplet.ext
#print axioms Multiplet.face_ne_zero
#print axioms proportional
#print axioms exists_nonzero_multiplet
#print axioms exists_unique_multiplet_line
#print axioms data
#print axioms Single
#print axioms Mixed
#print axioms ShellIntegral
#print axioms MarkedPairing
#print axioms stress_inner
#print axioms mixed_of_represents
#print axioms Mixed.single
#print axioms integral_of_represents
#print axioms ShellIntegral.marked
#print axioms exists_realized_multiplet
#print axioms exists_common_multiplet
#print axioms Single.unique
#print axioms exists_unique_common_multiplet
#print axioms exists_unique_stress_multiplet
