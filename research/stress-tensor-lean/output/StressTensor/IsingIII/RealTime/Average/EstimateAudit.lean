module

import StressTensor.IsingIII.RealTime.Average.Estimate

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Average.power_add
#check @Average.power_smul
#check @Average.shift_mono
#check @Average.power_mono
#check @Average.cost
#check @Average.cost_nonneg
#check @Average.graph_bound

#print axioms Average.power_add
#print axioms Average.power_smul
#print axioms Average.shift_mono
#print axioms Average.power_mono
#print axioms Average.cost
#print axioms Average.cost_nonneg
#print axioms Average.graph_bound
