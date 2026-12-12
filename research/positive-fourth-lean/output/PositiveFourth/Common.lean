module

public import PositiveFourth.Separation
public import PositiveFourth.Unit
import NonzeroQFT.ProbeLimit
import NonzeroQFT.Magnetization

/-! All assertions below refer to the law on a specified sequence of radii.
The input probe fixes the units once and for all. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The OS limit in the given probe units, with a negative diagonal
cumulant for every nonzero positive test and a negative separated cumulant. -/
structure PositiveFourthLimit (ν : CriticalState) (p : NormalizationProbe)
    (N : ℕ → ℕ) (μ : FieldLaw) : Prop where
  increasing : StrictMono N
  tangent : IsProbeTangent ν p (inverseScale N) μ
  moments : ProbeMomentsConverge ν p (inverseScale N) μ
  normalized : IsVarianceNormalized p μ
  qft : IsQFTTangent ν μ
  strictFourth : StrictFourth μ
  separated : NegativeSeparatedFourth μ

variable {ν : CriticalState} {p : NormalizationProbe} {N : ℕ → ℕ} {μ : FieldLaw}

/-- Each test's fourth cumulant is multiplied by the fourth power. -/
theorem StrictFourth.smul (h : StrictFourth μ) {c : ℝ} (hc : 0 < c) :
    StrictFourth (μ.map (fun ω => c • ω)) := by
  intro f hf hne
  rw [integral_pow_fieldLaw_smul, integral_pow_fieldLaw_smul]
  exact lt_of_eq_of_lt (by ring) (mul_neg_of_pos_of_neg (pow_pos hc 4) (h f hf hne))

theorem NegativeSeparatedFourth.smul (h : NegativeSeparatedFourth μ) {c : ℝ} (hc : 0 < c) :
    NegativeSeparatedFourth (μ.map (fun ω => c • ω)) := by
  obtain ⟨g, hn, hcpt, hd, hneg⟩ := h
  refine ⟨g, hn, hcpt, hd, ?_⟩
  rw [connectedMoment_fieldLaw_smul]
  exact mul_neg_of_pos_of_neg (pow_pos hc _) hneg

namespace PositiveFourthLimit

theorem positive (h : PositiveFourthLimit ν p N μ) (j : ℕ) : 0 < N j :=
  Nat.cast_pos.mp (inv_pos.mp (h.tangent.1.1 j))

theorem decreasing (h : PositiveFourthLimit ν p N μ) : StrictAnti (inverseScale N) := by
  intro i j hij
  exact (inv_lt_inv₀ (Nat.cast_pos.mpr (h.positive j)) (Nat.cast_pos.mpr (h.positive i))).mpr
    (Nat.cast_lt.mpr (h.increasing hij))

/-- Exhibit the original positive-field-unit formulation on this very mesh.
This avoids losing the mesh by projecting out the existential in `IsQFTTangent`. -/
theorem fieldLimit (h : PositiveFourthLimit ν p N μ) :
    ∃ z : ℝ → FieldUnit, IsFieldLimit ν atTop (inverseScale N) z μ :=
  h.tangent.exists_isFieldLimit h.moments
    (.of_forall fun j => isMagnetizationAtMesh (h.tangent.1.1 j)) h.qft.2.2.2

theorem nonzero (h : PositiveFourthLimit ν p N μ) : IsNonzeroLaw μ := by
  intro he
  have hunit := h.normalized.2.2
  simp [he] at hunit

/-- Compatibility with the set-partition definition of the connected moment. -/
theorem connected_neg (h : PositiveFourthLimit ν p N μ) (f : RealTest)
    (hf : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
    connectedMoment μ (fun _ : Fin 4 => f) < 0 := by
  rw [← neg_pos, ← fourthDeficit_eq_neg_connected μ h.qft.2.1, fourthDeficit_const]
  apply sub_pos.mpr
  simpa only [mixedMoment, Fin.prod_const] using sub_neg.mp (h.strictFourth f hf hne)

/-- The same specified test, including the normalization probe itself,
rules out every Gaussian law, even one of variance zero. -/
theorem not_gaussian (h : PositiveFourthLimit ν p N μ) (f : RealTest)
    (hf : ∀ x, 0 ≤ f x) (hne : f ≠ 0) (m : ℝ) (v : NNReal) :
    μ.toMeasure.map (fun ω : TemperedField => ω f) ≠ gaussianReal m v := by
  intro he
  have hlaw : HasLaw (fun ω : TemperedField => ω f) (gaussianReal m v) μ.toMeasure :=
    ⟨(continuous_eval_const f).aemeasurable, he⟩
  exact (sub_neg.mp (h.strictFourth f hf hne)).ne
    (fourth_moment_eq_of_gaussianLaw hlaw (h.qft.2.1 f))

/-- A fixed test also has a strictly positive deficit on the tail of the
original lattice sequence. Both the bound and the tail may depend on it. -/
theorem eventually_deficit (h : PositiveFourthLimit ν p N μ) (f : RealTest)
    (hf : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop,
      d < fourthDeficit (probeFieldLaw ν p (inverseScale N j)) (fun _ => f) := by
  have hp : 0 < fourthDeficit μ (fun _ => f) := by
    rw [fourthDeficit_eq_neg_connected μ h.qft.2.1]
    exact neg_pos.mpr (h.connected_neg f hf hne)
  obtain ⟨d, hd, hlt⟩ := exists_between hp
  exact ⟨d, hd, (h.moments.tendsto_fourthDeficit (fun _ => f)).eventually_const_lt hlt⟩

end PositiveFourthLimit

/-- The base law has variance one at the fixed probe. Every other probe uses
the very same radii and a single positive multiple of that law. -/
theorem CriticalState.exists_positiveFourth_all_probes (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), PositiveFourthLimit ν selectionProbe N μ ∧
      ∀ p : NormalizationProbe, ∃ c : ℝ, 0 < c ∧
        PositiveFourthLimit ν p N (μ.map (fun ω => c • ω)) := by
  obtain ⟨N, μ, ht, hd⟩ := ν.exists_strictFourth_tangent
  have hs := ht.negativeSeparatedFourth
  have hn : IsVarianceNormalized selectionProbe μ := by
    refine ⟨fun f => ⟨?_, ht.qft.2.1 f⟩, ?_, ht.tangent.selectionProbe_secondMoment ht.moments⟩
    · simpa only [Fin.prod_const, pow_one] using (ht.moments 1 (fun _ => f)).1
    · simpa only [Fin.prod_const] using (ht.moments 2 (fun _ => selectionProbe.test)).1
  refine ⟨N, μ, ⟨ht.increasing, ht.tangent, ht.moments, hn, ht.qft, hd, hs⟩, fun p => ?_⟩
  obtain ⟨c, hc, htp, hmp, hnp, hq⟩ := ht.changeUnit p
  exact ⟨c, hc, ht.increasing, htp, hmp, hnp, hq, hd.smul hc, hs.smul hc⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
