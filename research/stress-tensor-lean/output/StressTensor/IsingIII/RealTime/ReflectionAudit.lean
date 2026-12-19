module

import StressTensor.IsingIII.RealTime.Reflection

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @component
#check @sign
#check @phase
#check @phase_norm
#check @phase_conj
#check @time_axis
#check @time_component
#check @time_motion
#check @time_sample
#check @time_norm
#check @time_reflection
#check @time_cube
#check @Source.reflection
#check @Source.reflect_component

#print axioms component
#print axioms sign
#print axioms phase
#print axioms phase_norm
#print axioms phase_conj
#print axioms time_axis
#print axioms time_component
#print axioms time_motion
#print axioms time_sample
#print axioms time_norm
#print axioms time_reflection
#print axioms time_cube
#print axioms Source.reflection
#print axioms Source.reflect_component
