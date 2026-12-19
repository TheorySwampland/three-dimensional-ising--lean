module

import StressTensor.IsingIII.Score.Sparse.Union

open StressTensor.IsingIII.Score.Sparse

#check @IsLocalWeight.continuous_tested
#print axioms IsLocalWeight.continuous_tested
#check @IsLocalWeight.measurable_tested
#print axioms IsLocalWeight.measurable_tested
#check @tested_probability_le_of_rare
#print axioms tested_probability_le_of_rare
#check @vanishes_of_rare
#print axioms vanishes_of_rare
#check @Vanishes.tendstoInMeasure
#print axioms Vanishes.tendstoInMeasure
#check @Vanishes.probability_zero
#print axioms Vanishes.probability_zero
