module

import StressTensor.IsingIII.Conservation.Gibbs.Main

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

#check @isGibbs_of_free
#print axioms isGibbs_of_free

#check @conditionalAverage_pos
#print axioms conditionalAverage_pos

#check @IsGibbs.integral_pos
#print axioms IsGibbs.integral_pos

#check @IsGibbs.pattern_pos
#print axioms IsGibbs.pattern_pos

#check @IsGibbs.average_mul
#print axioms IsGibbs.average_mul

#check @IsGibbs.contact
#print axioms IsGibbs.contact

#check @contact_iff_exterior
#print axioms contact_iff_exterior

#check @gibbs_relative_translation
#print axioms gibbs_relative_translation

#check @gibbs_relative_translation_of_exterior
#print axioms gibbs_relative_translation_of_exterior

#check @gibbs_relative_translation_exterior
#print axioms gibbs_relative_translation_exterior

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
