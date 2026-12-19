module

import StressTensor.IsingIII.RealTime.Chain.Trace.Pair

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @test_record
#check @external_product
#check @external_inner
#check @slice_integrable
#check @trace_complex

#print axioms test_record
#print axioms external_product
#print axioms external_inner
#print axioms slice_integrable
#print axioms trace_complex
