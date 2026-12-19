module

import StressTensor.IsingIII.RealTime.Chain.Core

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @coordinates
#check @coordinates_continuation
#check @coordinates_heat
#check @coordinates_mem
#check @word_core

#print axioms coordinates
#print axioms coordinates_continuation
#print axioms coordinates_heat
#print axioms coordinates_mem
#print axioms word_core
