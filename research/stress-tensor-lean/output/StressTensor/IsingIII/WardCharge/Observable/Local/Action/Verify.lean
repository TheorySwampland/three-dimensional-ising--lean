module

import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Main

/-! Verification of the local transfer through the vacuum and generator graphs. -/

open StressTensor.IsingIII.WardCharge.Observable.Local

#check @derivative_of_total_pairing
#print axioms derivative_of_total_pairing
#check @pair_closure
#print axioms pair_closure
#check @derivative_of_local_word
#print axioms derivative_of_local_word
#check @derivative_of_affiliated_word
#print axioms derivative_of_affiliated_word
#check @derivative_of_block
#print axioms derivative_of_block
#check @derivative_of_letter
#print axioms derivative_of_letter
#check @derivative_sum
#print axioms derivative_sum
