import NonzeroQFT
import NonGaussianQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

-- The three comparison targets, in their original namespace.
#check exists_nonzero_qft_limit
#check exists_non_gaussian_qft_limit
#check Auxiliary.NonGaussianity.exists_nonGaussian_tangent

-- The common scale and the two lattice estimates.
#check CriticalState.exists_fourthTangent
#print FourthTangent
#check FourthTangent.forall_probe
#check IsProbeTangent.changeProbe_fourth_ne
#check CriticalState.hasFourthCumulantBound
#print HasFourthCumulantBound
#check CriticalState.hasSupervolumeSusceptibility
#print HasSupervolumeSusceptibility

-- The OS, convergence, and detection predicates.
#print IsQFTTangent
#print HasOSMoments
#print HasPositiveReflectedPairing
#print IsProbeTangent
#print ProbeMomentsConverge
#print HasSeparatedConnectedMoment
#print HasNonGaussianMarginal

#print axioms exists_nonzero_qft_limit
#print axioms exists_non_gaussian_qft_limit
#print axioms Auxiliary.NonGaussianity.exists_nonGaussian_tangent
#print axioms CriticalState.exists_fourthTangent
#print axioms FourthTangent.forall_probe
#print axioms CriticalState.hasFourthCumulantBound
#print axioms CriticalState.hasSupervolumeSusceptibility
