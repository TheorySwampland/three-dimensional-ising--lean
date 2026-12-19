module

import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Mass.Main

/-! Audit the volume, window mass, and pinching limits in this chart. -/

open StressTensor.IsingIII.RadialSpin.Intrinsic

#check @k_weight_limit
#print axioms k_weight_limit
#check @k_volume
#print axioms k_volume
#check @k_mass_of_apply
#print axioms k_mass_of_apply
#check @k_mass
#print axioms k_mass
#check @k_mass_limit
#print axioms k_mass_limit
