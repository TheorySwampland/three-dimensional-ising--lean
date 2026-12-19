module

import StressTensor.IsingIII.RealTime.Chain.Trace.Exchange

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @trace_product
#check @sharpReading
#check @sharp
#check @magnetic_spatial

#print axioms trace_product
#print axioms sharpReading
#print axioms sharp
#print axioms magnetic_spatial
