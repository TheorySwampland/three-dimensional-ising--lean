module

import StressTensor.IsingIII.RealTime.Transport.Action

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Source.joint_cons
#check @Source.joint_original
#check @Source.joint_represents
#check @Source.joint_magnetic
#check @Source.joint_stress
#check @Source.joint_regular
#check @Chain.magnetic_word
#check @PointMatrix.Hermitian.pair
#check @Motion.Action.smooth_iff
#check @Motion.Action.vector
#check @Motion.lorentz_letter
#check @Motion.dilation_letter

#check @Transport.mark
#check @Transport.Moments
#check @Transport.position
#check @Transport.left_ne
#check @Transport.right_ne
#check @Transport.surround
#check @Transport.letters
#check @Transport.marked_list
#check @Transport.surround_transform
#check @Transport.left_word
#check @Transport.middle
#check @Transport.matrix
#check @Transport.transformed_ext
#check @Transport.tensor_word
#check @Transport.magnetic_word
#check @Transport.magnetic
#check @Transport.tensor
#check @Transport.lorentz
#check @Transport.identity_action
#check @Transport.scale
#check @Transport.preserves
#check @Transport.physical_lorentz
#check @Transport.physical_scale

#print axioms Transport.mark
#print axioms Transport.Moments
#print axioms Transport.position
#print axioms Transport.left_ne
#print axioms Transport.right_ne
#print axioms Transport.surround
#print axioms Transport.letters
#print axioms Transport.marked_list
#print axioms Transport.surround_transform
#print axioms Transport.left_word
#print axioms Transport.middle
#print axioms Transport.matrix
#print axioms Transport.transformed_ext
#print axioms Transport.tensor_word
#print axioms Transport.magnetic_word
#print axioms Transport.magnetic
#print axioms Transport.tensor
#print axioms Transport.lorentz
#print axioms Transport.identity_action
#print axioms Transport.scale
#print axioms Transport.preserves
#print axioms Transport.physical_lorentz
#print axioms Transport.physical_scale
