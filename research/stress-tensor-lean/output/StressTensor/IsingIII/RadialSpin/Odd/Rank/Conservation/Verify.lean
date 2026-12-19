module

import StressTensor.IsingIII.RadialSpin.Odd.Rank.Conservation.Slice

open StressTensor.IsingIII.RadialSpin.Odd

set_option pp.proofs true

#check @Rank.Acts.row_null
#check @Rank.primary_acts
#check @Rank.divergence
#check @Rank.slice_conserved
#print axioms Rank.Acts.row_null
#print axioms Rank.primary_acts
#print axioms Rank.divergence
#print axioms Rank.slice_conserved
