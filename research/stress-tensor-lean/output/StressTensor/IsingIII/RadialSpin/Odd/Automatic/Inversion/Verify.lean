module

import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Inversion.Main

open StressTensor.IsingIII.RadialSpin.Odd.Automatic

set_option pp.proofs true

#check @far_inverse
#check @reflected_pair
#check @insert_differentiable
#check @exterior_divergence
#check @centered_exterior
#check @reflected_pullback
#check @inverted_divergence
#print axioms far_inverse
#print axioms reflected_pair
#print axioms insert_differentiable
#print axioms exterior_divergence
#print axioms centered_exterior
#print axioms reflected_pullback
#print axioms inverted_divergence
