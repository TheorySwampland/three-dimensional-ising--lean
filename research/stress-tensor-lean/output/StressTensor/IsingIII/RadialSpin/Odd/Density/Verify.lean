module

import StressTensor.IsingIII.RadialSpin.Odd.Density.Main

open StressTensor.IsingIII.RadialSpin.Odd.Density

set_option pp.proofs true

#check @detect_tests
#check @of_tests
#check @product_memLp
#check @magneticProduct
#check @magneticProduct_ae
#check @magneticProduct_local
#check @magneticProduct_bounded
#check @inner_magneticProduct
#check @clip_continuous
#check @clip_reading
#check @clip_pair_limit
#check @exchange
#check @integral_eq
#check @orthogonal
#check @orthogonal_inside
#check @orthogonal_outside
#check @of_functional

#print axioms detect_tests
#print axioms of_tests
#print axioms product_memLp
#print axioms magneticProduct
#print axioms magneticProduct_ae
#print axioms magneticProduct_local
#print axioms magneticProduct_bounded
#print axioms inner_magneticProduct
#print axioms clip_continuous
#print axioms clip_reading
#print axioms clip_pair_limit
#print axioms exchange
#print axioms integral_eq
#print axioms orthogonal
#print axioms orthogonal_inside
#print axioms orthogonal_outside
#print axioms of_functional
