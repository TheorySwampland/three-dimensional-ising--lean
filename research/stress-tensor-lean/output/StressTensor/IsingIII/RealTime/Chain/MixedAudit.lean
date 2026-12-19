module

import StressTensor.IsingIII.RealTime.Chain.Mixed

open StressTensor.IsingIII.RealTime.Chain

set_option pp.proofs true

#check @shell_above
#check @shell_below
#check @slot_cap
#check @mixed
#check @ordered_kernel
#check @exists_mixed

#print axioms shell_above
#print axioms shell_below
#print axioms slot_cap
#print axioms mixed
#print axioms ordered_kernel
#print axioms exists_mixed
