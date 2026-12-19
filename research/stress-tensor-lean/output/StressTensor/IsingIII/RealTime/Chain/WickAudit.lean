module

import StressTensor.IsingIII.RealTime.Chain.Wick

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @slotPhase
#check @wickLetter
#check @wick
#check @wickLetter_eq
#check @prod_smul
#check @wick_eq
#check @wick_kernel
#check @wick_back

#print axioms slotPhase
#print axioms wickLetter
#print axioms wick
#print axioms wickLetter_eq
#print axioms prod_smul
#print axioms wick_eq
#print axioms wick_kernel
#print axioms wick_back
