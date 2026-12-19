module

import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Unit
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Gram
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit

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

#check @tendsto_inner_words
#print axioms tendsto_inner_words
#check @dist_of_gram
#print axioms dist_of_gram
#check @tendsto_vector
#print axioms tendsto_vector
#check @gram
#print axioms gram
#check @vector_empty
#print axioms vector_empty
#check @identification_tendsto
#print axioms identification_tendsto
