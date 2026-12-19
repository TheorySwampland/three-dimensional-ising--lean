module

import StressTensor.IsingIII.RealTime.Chain.Trace.Layer

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @slice_continuous
#check @layer_integral
#check @layer_limit
#check @outside
#check @outside_subset
#check @trace_real

#print axioms slice_continuous
#print axioms layer_integral
#print axioms layer_limit
#print axioms outside
#print axioms outside_subset
#print axioms trace_real
