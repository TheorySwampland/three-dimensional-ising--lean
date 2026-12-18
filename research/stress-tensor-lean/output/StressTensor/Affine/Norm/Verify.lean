module

import StressTensor.Affine.Norm.Main
import StressTensor.Affine.Norm.Patch
import StressTensor.Affine.Norm.Assembly
import StressTensor.Affine.Norm.Spread.Main
import StressTensor.Affine.Norm.Spread.Separated
import StressTensor.Affine.Norm.Spread.Regular

namespace StressTensor.Affine

#print axioms Norm.split_score_l2
#print axioms Norm.padded_score_l2
#print axioms Norm.energy_limit
#print axioms Norm.tangent_fourth
#print axioms Norm.conditional_fourth
#print axioms Norm.local_of_patch
#print axioms Norm.global_of_local
#print axioms Norm.translation_of_global
#print axioms Norm.local_bound
#print axioms Norm.global_bound
#print axioms Norm.translation_bound
#print axioms Spread.exists_data
#print axioms Spread.Data.separated
#print axioms Spread.regular

end StressTensor.Affine
