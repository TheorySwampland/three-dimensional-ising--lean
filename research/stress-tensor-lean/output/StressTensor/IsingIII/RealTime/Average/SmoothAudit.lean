module

import StressTensor.IsingIII.RealTime.Average.Smooth

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Average.orbit_smooth
#check @Average.orbit_derivative
#check @Average.derivative_of_orbit
#check @Average.energy_op
#check @Average.shift_op
#check @Average.smooth

#print axioms Average.orbit_smooth
#print axioms Average.orbit_derivative
#print axioms Average.derivative_of_orbit
#print axioms Average.energy_op
#print axioms Average.shift_op
#print axioms Average.smooth
