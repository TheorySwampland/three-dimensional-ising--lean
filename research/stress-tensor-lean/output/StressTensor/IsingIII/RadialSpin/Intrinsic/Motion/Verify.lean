module

import StressTensor.IsingIII.RadialSpin.Intrinsic.Motion.Main

open StressTensor.IsingIII.RadialSpin.Intrinsic

set_option pp.proofs true

#check @project_outward
#check @project_reflect
#print axioms project_outward
#print axioms project_reflect

#check @reflect_magneticProduct
#check @exteriorProduct_scale
#check @exteriorProduct_reflect
#print axioms reflect_magneticProduct
#print axioms exteriorProduct_scale
#print axioms exteriorProduct_reflect

#check @exterior_scale
#check @exterior_reflect
#check @exterior_turn
#print axioms exterior_scale
#print axioms exterior_reflect
#print axioms exterior_turn
