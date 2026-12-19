module

import StressTensor.IsingIII.RealTime.Transfer

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @above
#check @below
#check @shifted_local
#check @shift_add
#check @shift_zero
#check @shift_above
#check @shift_below
#check @separate_zero
#check @separate_at
#check @reverse
#check @reverse_ae
#check @reverse_twice
#check @project_reverse
#check @receive_above
#check @receive_below
#check @shift_receive
#check @reverse_receive
#check @project_receive_neg

#print axioms above
#print axioms below
#print axioms shifted_local
#print axioms shift_add
#print axioms shift_zero
#print axioms shift_above
#print axioms shift_below
#print axioms separate_zero
#print axioms separate_at
#print axioms reverse
#print axioms reverse_ae
#print axioms reverse_twice
#print axioms project_reverse
#print axioms receive_above
#print axioms receive_below
#print axioms shift_receive
#print axioms reverse_receive
#print axioms project_receive_neg
