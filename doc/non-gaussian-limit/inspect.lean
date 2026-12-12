import NonzeroQFT
import NonGaussianQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

-- Boundary convention, field unit and probe normalization.
#print weight
#print criticalBeta
#print IsFreeBoundaryState
#print RealTest
#print TemperedField
#print FieldUnit
#print rawMagnetization
#print NormalizationProbe
#print normalization
#print normalizedMagnetization
#print selectionProbe
#print IsMesh
#print IsFieldLimit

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
#print RepresentsFieldMoments
#print IsEuclideanInvariant
#print ConstructiveQFT.OsterwalderSchraderAxiom.OsterwalderSchraderFamily
#print ConstructiveQFT.OsterwalderSchraderAxiom.LinearGrowth
#print HasPositiveReflectedPairing
#print IsProbeTangent
#print ProbeMomentsConverge
#print connectedMoment
#print HasSeparatedConnectedMoment
#print HasNonGaussianMarginal

#print axioms exists_nonzero_qft_limit
#print axioms exists_non_gaussian_qft_limit
#print axioms Auxiliary.NonGaussianity.exists_nonGaussian_tangent
#print axioms CriticalState.exists_fourthTangent
#print axioms FourthTangent.forall_probe
#print axioms CriticalState.hasFourthCumulantBound
#print axioms CriticalState.hasSupervolumeSusceptibility
