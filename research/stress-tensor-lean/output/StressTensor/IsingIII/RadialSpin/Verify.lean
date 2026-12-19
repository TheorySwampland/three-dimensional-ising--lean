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

#print axioms Multiplet
#print axioms Multiplet.smul
#print axioms Multiplet.ext
#print axioms Multiplet.face_ne_zero
#print axioms proportional
#print axioms exists_nonzero_multiplet
#print axioms exists_unique_multiplet_line
