module

import StressTensor.IsingIII.RealTime.Average.Graph

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Average.energy_inner
#check @Average.power_inner
#check @Average.time_smooth
#check @Average.power_time
#check @Average.power_op
#check @Average.strong_graph
#check @Average.continuous_of_bound
#check @Average.strong_graph_of_bound
#check @Average.strong_graph_op

#print axioms Average.energy_inner
#print axioms Average.power_inner
#print axioms Average.time_smooth
#print axioms Average.power_time
#print axioms Average.power_op
#print axioms Average.strong_graph
#print axioms Average.continuous_of_bound
#print axioms Average.strong_graph_of_bound
#print axioms Average.strong_graph_op
