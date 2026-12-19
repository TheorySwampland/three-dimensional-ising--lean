module

import StressTensor.IsingIII.Deformation.Support
import StressTensor.IsingIII.Deformation.Envelope
import StressTensor.IsingIII.Deformation.Gram
import StressTensor.IsingIII.Deformation.Statistic
import StressTensor.IsingIII.Deformation.Integral
import StressTensor.IsingIII.Deformation.Cone
import StressTensor.IsingIII.Deformation.Pull
import StressTensor.IsingIII.Deformation.Profile
import StressTensor.IsingIII.Deformation.Array
import StressTensor.IsingIII.Deformation.Main

open StressTensor.IsingIII.Deformation

#check @Change.Pulls.compact
#print axioms Change.Pulls.compact
#check @Change.Pulls.disjoint
#print axioms Change.Pulls.disjoint
#check @Change.Pulls.nonneg
#print axioms Change.Pulls.nonneg

#check @Change.deriv_ne
#print axioms Change.deriv_ne
#check @Change.jac_cancel
#print axioms Change.jac_cancel
#check @Change.weight_smooth
#print axioms Change.weight_smooth
#check @Change.exists_pull
#print axioms Change.exists_pull
#check @Change.exists_cone
#print axioms Change.exists_cone
#check @mean_gap
#print axioms mean_gap
#check @singular_of_array
#print axioms singular_of_array
#check @gram_envelope
#print axioms gram_envelope
#check @Change.Pulls.ne_zero
#print axioms Change.Pulls.ne_zero
#check @Change.envelope
#print axioms Change.envelope

#check @profile_of_direction
#print axioms profile_of_direction
#check @profile_of_anisotropic
#print axioms profile_of_anisotropic

#check @Profile.singular
#print axioms Profile.singular

#check @singular_of_direction
#print axioms singular_of_direction
#check @singular_of_anisotropic
#print axioms singular_of_anisotropic
#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.mutually_singular_deformation
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.mutually_singular_deformation
