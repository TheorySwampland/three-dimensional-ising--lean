import AtlasTangent.Main
import Lean.Elab.Command

/-! Verify the compiled solution environment without loading the challenges. -/

set_option autoImplicit false
set_option pp.proofs false

open Lean in
set_option maxHeartbeats 2500000 in
run_cmd do
  let modules := (← getEnv).allImportedModuleNames
  for stem in ["AtlasTangent", "ResearchAtlas", "ConstructiveQFT", "PositiveFourth",
      "NonzeroQFT", "NonGaussianQFT", "SchwartzNuclear", "Code", "Bochner", "Hilbert6"] do
    let selected := modules.filter fun m => m.toString.startsWith (stem ++ ".")
    IO.println s!"{stem} modules = {selected.size}"
    if stem == "ResearchAtlas" || stem == "ConstructiveQFT" then
      for name in selected do
        IO.println name
  for name in modules do
    let s := name.toString
    if (s.splitOn ".").contains "Challenge" then
      throwError "Unexpected Challenge dependency {name}"
    if s.startsWith "ResearchAtlas." &&
       s != "ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.Definition" then
      throwError "Unexpected Atlas dependency {name}"
    if s.startsWith "ConstructiveQFT." &&
       !(s.startsWith "ConstructiveQFT.OsterwalderSchraderAxiom." ||
         s.startsWith "ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation." ||
         s.endsWith ".Definition") then
      throwError "Unexpected constructive QFT dependency {name}"
  IO.println "No Challenge in the solution imports."

#check @ResearchAtlas.Atlas0089IsingSubsequentialQftExistence.exists_variance_normalized_subsequential_limit
#print axioms ResearchAtlas.Atlas0089IsingSubsequentialQftExistence.exists_variance_normalized_subsequential_limit
#check @ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian.exists_variance_normalized_non_gaussian_subsequential_limit
#print axioms ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian.exists_variance_normalized_non_gaussian_subsequential_limit

#print ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.IsVanishingMesh
#print ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.IsVarianceNormalizedLimit
#print ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.HasReconstructibleMoments
#print ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit.IsVarianceNormalized
#print ConstructiveQFT.Model.Ising3D.PolynomialCluster
#print ConstructiveQFT.Model.Ising3D.NonGaussianConformalScalingLimit.HasNonGaussianMarginal

open AtlasTangent ConstructiveQFT.Model.Ising3D.ScalingLimit

#check @exists_common
#check @atlasLimit
#check @gaussianProbe_apply
#check @gaussian_secondMoment_lower
#check @exists_tangent_with_decay
#check @changeProbe
#check @polynomialCluster
#check @polynomialReflectionPositive
#check @positiveReflectedPairing
#check @PositiveFourthLimit.not_gaussian
#check @FourthTangent.changeUnit
#check @BubbleScales.strictFourth

#print axioms exists_common
#print axioms atlasLimit
#print axioms criticalFreeBoundary
#print axioms inLaw
#print axioms inMixedMoments
#print axioms gaussianProbe_apply
#print axioms gaussian_secondMoment_lower
#print axioms varianceNormalized
#print axioms exists_tangent_with_decay
#print axioms changeProbe
#print axioms compactClipCluster
#print axioms exists_shift_bound
#print axioms clipMean_sub_le
#print axioms clipCluster
#print axioms covariance_zero
#print axioms polynomialCluster
#print axioms polynomialCluster_smul
#print axioms polynomialReflectionPositive
#print axioms positiveReflectedPairing
#print axioms PositiveFourthLimit.not_gaussian
#print axioms FourthTangent.changeUnit
#print axioms BubbleScales.strictFourth
#print axioms FourthTangent.negativeSeparatedFourth
#print axioms CriticalState.exists_fourthTangent_of_deficit
#print axioms CriticalState.hasFourthCumulantBound
#print axioms FieldMirror.tangent_polynomialPositivity
#print axioms exists_uniform_clippedMomentCovariance_error
#print axioms absoluteCrossCovariance_le_of_pointwiseDecay
#print axioms CriticalState.hasSupervolumeSusceptibility
#print axioms criticalState_nonempty
#print axioms GaussianField.schwartzHermiteBasisNd
#print axioms DSS.covariance_le_zero_field
