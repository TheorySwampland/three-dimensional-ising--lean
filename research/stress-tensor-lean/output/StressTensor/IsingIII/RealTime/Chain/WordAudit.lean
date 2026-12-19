module

import StressTensor.IsingIII.RealTime.Chain.Word

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @bundle
#check @bundle_cap
#check @bundle_ae
#check @bundle_local
#check @segment_one
#check @word
#check @word_eq
#check @word_vacuum

#print axioms bundle
#print axioms bundle_cap
#print axioms bundle_ae
#print axioms bundle_local
#print axioms segment_one
#print axioms word
#print axioms word_eq
#print axioms word_vacuum
