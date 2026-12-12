import PositiveFourth.Projection
import NonGaussianQFT.Deletion.DSSInfluence

/-! Read-only signature and axiom checks. This file is outside the library glob.
The direct type check below uses reciprocal radii, real Schwartz maps and
the actual fourth moment integral in place of the new predicates. -/

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory

set_option pp.proofs false
set_option autoImplicit false

example (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N ∧ (∀ j, 0 < N j) ∧
      IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ ∧
      ProbeMomentsConverge ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ ∧
      IsVarianceNormalized selectionProbe μ ∧
      (∃ z : ℝ → FieldUnit, IsFieldLimit ν atTop (fun j => (N j : ℝ)⁻¹) z μ) ∧
      IsNonzeroLaw μ ∧ HasOSMoments μ ∧ HasPositiveReflectedPairing μ ∧
      (∀ f : SchwartzMap (Point 2) ℝ, (∀ x, 0 ≤ f x) → f ≠ 0 →
        (∫ ω : TemperedField, (ω f)^4 ∂μ.toMeasure) -
          3 * (∫ ω : TemperedField, (ω f)^2 ∂μ.toMeasure)^2 < 0) := by
  obtain ⟨N, μ, hN, hp, _, ht, hm, hu, hz, hn, hq, h4, _⟩ := ν.exists_strict_fourth_qft_limit
  exact ⟨N, μ, hN, hp, ht, hm, hu, hz, hn, hq.2.2.1, hq.2.2.2, h4⟩

#check @CriticalState.exists_strict_fourth_qft_limit
#check @CriticalState.exists_positiveFourth_all_probes
#check @exists_positive_fourth_qft_limit
#print PositiveFourthLimit
#print StrictFourth
#print NegativeSeparatedFourth
#check @PositiveFourthLimit.connected_neg
#check @PositiveFourthLimit.not_gaussian
#check @PositiveFourthLimit.eventually_deficit
#check @ProbeMomentsConverge.abs_fourthDeficit_le
#check @exists_nonzero_qft_limit
#check @exists_non_gaussian_qft_limit
#check @Auxiliary.NonGaussianity.exists_nonGaussian_tangent

#print axioms CriticalState.exists_strict_fourth_qft_limit
#print axioms CriticalState.exists_positiveFourth_all_probes
#print axioms exists_positive_fourth_qft_limit
#print axioms PositiveFourthLimit.connected_neg
#print axioms PositiveFourthLimit.not_gaussian
#print axioms PositiveFourthLimit.eventually_deficit
#print axioms CriticalState.exists_strictFourth_tangent
#print axioms FourthTangent.negativeSeparatedFourth
#print axioms ProbeMomentsConverge.abs_fourthDeficit_le
#print axioms hasSum_fourthDeficit_probeFieldLaw
#print axioms CriticalState.spin_four_le
#print axioms BubbleScales.window_bound
#print axioms SmallWindow.variance_pow_four_le
#print axioms exists_smallWindow_le
#print axioms FourthTangent.changeUnit
#print axioms connectedMoment_fieldLaw_smul
#print axioms CriticalState.exists_fourthTangent_with_bubble
#print axioms CriticalState.exists_fourthTangent_of_deficit
#print axioms CriticalState.hasFourthCumulantBound
#print axioms CriticalState.hasSupervolumeSusceptibility
#print axioms IsProbeTangent.probe_secondMoment_pos
#print axioms DSS.covariance_le_zero_field
#print axioms exists_nonzero_qft_limit
#print axioms exists_non_gaussian_qft_limit
#print axioms Auxiliary.NonGaussianity.exists_nonGaussian_tangent
