module

import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Unit

open StressTensor.IsingIII.OPE.Buffered.Magnetic

#check @Ordered
#print axioms Ordered
#check @Ordered.injective
#print axioms Ordered.injective
#check @Narrows
#print axioms Narrows
#check @Ordered.exists_narrowing
#print axioms Ordered.exists_narrowing
#check @vector
#print axioms vector
#check @unit_joint
#print axioms unit_joint
#check @unit_word
#print axioms unit_word
#check @identification_word
#print axioms identification_word
