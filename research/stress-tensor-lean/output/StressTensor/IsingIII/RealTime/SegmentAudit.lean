module

import StressTensor.IsingIII.RealTime.Segment

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @opNorm_of_matrix
#check @receive_left
#check @receive_right
#check @compress_left
#check @compress_right
#check @shorten_left
#check @shorten_right
#check @StressTensor.IsingIII.RealTime.segment
#check @segment_inner
#check @segment_integral
#check @segment_norm
#check @segment_left
#check @segment_right
#check @segment_reflect

#print axioms opNorm_of_matrix
#print axioms receive_left
#print axioms receive_right
#print axioms compress_left
#print axioms compress_right
#print axioms shorten_left
#print axioms shorten_right
#print axioms StressTensor.IsingIII.RealTime.segment
#print axioms segment_inner
#print axioms segment_integral
#print axioms segment_norm
#print axioms segment_left
#print axioms segment_right
#print axioms segment_reflect
