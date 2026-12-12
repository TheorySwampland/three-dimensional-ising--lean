import PositiveFourth

/-! A type check for Theorem 2.2 in the article's notation.
It projects the existing common-law theorem and identifies its positive
scalar from unit variance. No new estimate or comparison target is used. -/

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
set_option autoImplicit false
set_option pp.proofs false

namespace Article

/-- All occurrences of the mesh, unit, law and tests are explicit. -/
def Conclusion (ν : CriticalState) (p : NormalizationProbe) (N : ℕ → ℕ) (μ : FieldLaw) : Prop :=
  StrictMono N ∧ (∀ j, 0 < N j) ∧
  IsProbeTangent ν p (fun j => (N j : ℝ)⁻¹) μ ∧
  ProbeMomentsConverge ν p (fun j => (N j : ℝ)⁻¹) μ ∧
  IsVarianceNormalized p μ ∧
  (∃ z : ℝ → FieldUnit, IsFieldLimit ν atTop (fun j => (N j : ℝ)⁻¹) z μ) ∧
  IsNonzeroLaw μ ∧ HasOSMoments μ ∧ HasPositiveReflectedPairing μ ∧
  (∀ f : SchwartzMap (Point 2) ℝ, (∀ x, 0 ≤ f x) → f ≠ 0 →
    (∫ ω : TemperedField, (ω f)^4 ∂μ.toMeasure) <
      3 * (∫ ω : TemperedField, (ω f)^2 ∂μ.toMeasure)^2) ∧
  (∃ g : Fin 4 → RealTest, (∀ i x, 0 ≤ g i x) ∧
    (∀ i, HasCompactSupport (g i : Point 2 → ℝ)) ∧
    Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ))
      (tsupport (g j : Point 2 → ℝ))) ∧ connectedMoment μ g < 0)

private theorem unpack {ν : CriticalState} {p : NormalizationProbe} {N : ℕ → ℕ}
    {μ : FieldLaw} (h : PositiveFourthLimit ν p N μ) : Conclusion ν p N μ :=
  ⟨h.increasing, h.positive, h.tangent, h.moments, h.normalized, h.fieldLimit,
    h.nonzero, h.qft.2.2.1, h.qft.2.2.2,
    fun f hf hne => sub_neg.mp (h.strictFourth f hf hne), h.separated⟩

/-- The normalization probe can be specified after choosing both radii and law. -/
theorem commonLaw (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), Conclusion ν selectionProbe N μ ∧
      ∀ p : NormalizationProbe,
        let V := ∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure
        let c := (Real.sqrt V)⁻¹
        0 < V ∧ 0 < c ∧ Conclusion ν p N (μ.map (fun ω => c • ω)) := by
  obtain ⟨N, μ, h, hp⟩ := ν.exists_positiveFourth_all_probes
  refine ⟨N, μ, unpack h, fun p => ?_⟩
  obtain ⟨c, hc, hcμ⟩ := hp p
  let V := ∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure
  have hV : 0 < V := h.tangent.probe_secondMoment_pos h.moments p
  have unit : c^2 * V = 1 :=
    (integral_pow_fieldLaw_smul μ c p.test 2).symm.trans hcμ.normalized.2.2
  have root := congrArg Real.sqrt unit
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_one] at root
  have factor : (Real.sqrt V)⁻¹ = c := by
    calc
      _ = (c * Real.sqrt V) * (Real.sqrt V)⁻¹ := by rw [root, one_mul]
      _ = c := by rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hV).ne', mul_one]
  refine ⟨hV, inv_pos.mpr (Real.sqrt_pos.mpr hV), ?_⟩
  change Conclusion ν p N (μ.map (fun ω => (Real.sqrt V)⁻¹ • ω))
  rw [factor]
  exact unpack hcμ

#print Conclusion
#check commonLaw
#print axioms commonLaw

end Article
