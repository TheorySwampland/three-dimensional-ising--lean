module

import StressTensor.IsingIII.RealTime.Chain.Product

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @packet_cap
#check @multiplier_packet
#check @contract
#check @segment_mul
#check @receive_vacuum
#check @segment_vacuum

#print axioms packet_cap
#print axioms multiplier_packet
#print axioms contract
#print axioms segment_mul
#print axioms receive_vacuum
#print axioms segment_vacuum
