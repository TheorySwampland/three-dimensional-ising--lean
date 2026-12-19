module

import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation.Frequency
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation.Vector

open StressTensor.IsingIII.OPE.Buffered.Magnetic

#check @pushScale_support
#print axioms pushScale_support
#check @pushWord
#print axioms pushWord
#check @pushWord_apply
#print axioms pushWord_apply
#check @jointPush
#print axioms jointPush
#check @jointPush_apply
#print axioms jointPush_apply
#check @dilation_joint
#print axioms dilation_joint
#check @wordLaplace_pushWord
#print axioms wordLaplace_pushWord
#check @physics_jointPush
#print axioms physics_jointPush
#check @positiveMomenta_smul
#print axioms positiveMomenta_smul
#check @matches_pushWord
#print axioms matches_pushWord
#check @dilation_pair_word
#print axioms dilation_pair_word
#check @dilation_word
#print axioms dilation_word
#check @Ordered.smul
#print axioms Ordered.smul
#check @Narrows.pushWord
#print axioms Narrows.pushWord
#check @dilation_vector
#print axioms dilation_vector
#check @dilation_symm_vector
#print axioms dilation_symm_vector
