module

public import PositiveFourth.Common
import NonzeroQFT.GriffithsBox

/-! A common nonzero OS tangent for the three-dimensional critical
nearest-neighbor Ising model, with a negative fourth cumulant on every
nonzero nonnegative real Schwartz test. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom

/-- Main statement with the quantifiers and the two strict signs displayed.
The normalization is fixed before any of the tested functions is chosen. -/
theorem CriticalState.exists_strict_fourth_qft_limit (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw),
      StrictMono N ∧ (∀ j, 0 < N j) ∧ StrictAnti (inverseScale N) ∧
      IsProbeTangent ν selectionProbe (inverseScale N) μ ∧
      ProbeMomentsConverge ν selectionProbe (inverseScale N) μ ∧
      IsVarianceNormalized selectionProbe μ ∧
      (∃ z : ℝ → FieldUnit, IsFieldLimit ν atTop (inverseScale N) z μ) ∧
      IsNonzeroLaw μ ∧ IsQFTTangent ν μ ∧
      (∀ f : RealTest, (∀ x, 0 ≤ f x) → f ≠ 0 →
        (∫ ω : TemperedField, (ω f)^4 ∂μ.toMeasure) -
          3 * (∫ ω : TemperedField, (ω f)^2 ∂μ.toMeasure)^2 < 0) ∧
      (∃ g : Fin 4 → RealTest, (∀ i x, 0 ≤ g i x) ∧
        (∀ i, HasCompactSupport (g i : Point 2 → ℝ)) ∧
        Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ))
          (tsupport (g j : Point 2 → ℝ))) ∧ connectedMoment μ g < 0) := by
  obtain ⟨N, μ, h, _⟩ := ν.exists_positiveFourth_all_probes
  exact ⟨N, μ, h.increasing, h.positive, h.decreasing, h.tangent, h.moments, h.normalized,
    h.fieldLimit, h.nonzero, h.qft, h.strictFourth, h.separated⟩

/-- A version with no parameters at all. The same radii work for every
normalization probe, with a single positive field multiplier per probe. -/
theorem exists_positive_fourth_qft_limit :
    ∃ (ν : CriticalState) (N : ℕ → ℕ) (μ : FieldLaw),
      PositiveFourthLimit ν selectionProbe N μ ∧
      ∀ p : NormalizationProbe, ∃ c : ℝ, 0 < c ∧
        PositiveFourthLimit ν p N (μ.map (fun ω => c • ω)) := by
  obtain ⟨ν⟩ := criticalState_nonempty
  exact ⟨ν, ν.exists_positiveFourth_all_probes⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
