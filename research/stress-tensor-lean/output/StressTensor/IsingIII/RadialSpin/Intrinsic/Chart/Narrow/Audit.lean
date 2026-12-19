module

import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Narrow.Main

/-! Types and axiom dependencies of the normalized magnetic windows. -/

open StressTensor.IsingIII.RadialSpin.Intrinsic

#check @k_mass_limit
#check @narrow_tsupport
#print axioms narrow_tsupport
#check @narrow_away
#print axioms narrow_away
#check @continuousAt_k
#print axioms continuousAt_k
#check @narrow_nonnegative
#print axioms narrow_nonnegative
#check @k_narrow_of_positive
#print axioms k_narrow_of_positive
#check @k_mass_tendsto
#print axioms k_mass_tendsto
#check @k_mass_eventually_pos
#print axioms k_mass_eventually_pos
#check @k_narrow
#print axioms k_narrow
