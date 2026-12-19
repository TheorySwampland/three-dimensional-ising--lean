module

import StressTensor.IsingIII.RealTime.Chain.Trace.Smear

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @sharpSmear
#check @magnetic_compression
#check @magnetic_integral
#check @magnetic_damped_inner
#check @magnetic_damped

#print axioms sharpSmear
#print axioms magnetic_compression
#print axioms magnetic_integral
#print axioms magnetic_damped_inner
#print axioms magnetic_damped
