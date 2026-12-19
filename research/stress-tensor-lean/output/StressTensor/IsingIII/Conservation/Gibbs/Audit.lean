module

import StressTensor.IsingIII.Conservation.Gibbs.Conditional

namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

#check @conditionalAverage
#print axioms conditionalAverage

#check @IsGibbs
#print axioms IsGibbs

#check @Reads.continuous
#print axioms Reads.continuous

#check @Reads.integrable
#print axioms Reads.integrable

#check @Reads.mul
#print axioms Reads.mul

#check @Reads.sub
#print axioms Reads.sub

#check @Reads.exterior
#print axioms Reads.exterior

#check @Reads.conditional
#print axioms Reads.conditional

#check @block_sum_pos
#print axioms block_sum_pos

#check @conditionalAverage_fill
#print axioms conditionalAverage_fill

#check @conditionalAverage_mul
#print axioms conditionalAverage_mul

#check @contact_iff_conditionalAverage
#print axioms contact_iff_conditionalAverage

#check @centered_contact
#print axioms centered_contact

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
