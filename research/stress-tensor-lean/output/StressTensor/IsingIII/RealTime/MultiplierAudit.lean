module

import StressTensor.IsingIII.RealTime.Multiplier

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Bulk
#check @record
#check @record_mono
#check @StressTensor.IsingIII.RealTime.mul_mem
#check @mulVec
#check @mulVec_ae
#check @mulVec_norm
#check @multiplier
#check @multiplier_ae
#check @multiplier_norm
#check @multiplier_local
#check @multiplier_inner
#check @multiplier_symmetric
#check @multiplier_real
#check @multiplier_exchange

#print axioms Bulk
#print axioms record
#print axioms record_mono
#print axioms StressTensor.IsingIII.RealTime.mul_mem
#print axioms mulVec
#print axioms mulVec_ae
#print axioms mulVec_norm
#print axioms multiplier
#print axioms multiplier_ae
#print axioms multiplier_norm
#print axioms multiplier_local
#print axioms multiplier_inner
#print axioms multiplier_symmetric
#print axioms multiplier_real
#print axioms multiplier_exchange
