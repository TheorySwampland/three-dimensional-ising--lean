module

public import NonzeroQFT.MomentCutoff
public import NonzeroQFT.MomentFerromagnetic
public import NonzeroQFT.MomentTail
public import NonzeroQFT.MomentTightness

/-! Relative one-cutoff ferromagnetic inequalities transfer every moment to a weak tangent. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- Tightness of a nonnegative probe and its relative fourth-moment inequality together
bound its second moments on the same sequence of meshes. -/
theorem IsProbeTangent.eventually_second_moment_le
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (ht : IsProbeTangent ν p a μ)
    (h : FerromagneticMomentEstimates ν) (g : RealTest) (hg : ∀ x, 0 ≤ g x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      (∫ ω : TemperedField, (ω g) ^ 2 ∂(probeFieldLaw ν p (a j)).toMeasure) ≤ B := by
  have heval : Continuous (fun ω : TemperedField => ω g) := continuous_eval_const g
  obtain ⟨R, hR, htail⟩ := NonzeroQFT.exists_eventually_measureReal_abs_ge_le_of_tendsto
    ht.2 heval (show 0 < (1 / 6 : ℝ) by norm_num)
  refine ⟨4 * R ^ 2, by positivity, ?_⟩
  filter_upwards [htail] with j hj
  apply NonzeroQFT.integral_sq_le_of_fourth_and_tail _ heval.measurable
    (integrable_probeFieldLaw_of_continuous ν p (ht.1.1 j) (heval.pow 2))
    (integrable_probeFieldLaw_of_continuous ν p (ht.1.1 j) (heval.pow 4))
    (h.probe_fourth p (ht.1.1 j) g hg) hR hj

/-- A weak tangent inherits all mixed moments from the Lebowitz and higher-moment
inequalities for single-cutoff magnetizations. -/
theorem IsProbeTangent.probeMomentsConverge_of_ferromagnetic
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (ht : IsProbeTangent ν p a μ)
    (h : FerromagneticMomentEstimates ν) : ProbeMomentsConverge ν p a μ := by
  apply ht.probeMomentsConverge
  apply HasUniformProbeMarginalBounds.mixed (hpos := ht.1.1)
  intro k f
  obtain ⟨g, hmajor, hbound⟩ := h.probe_envelope p f
  obtain ⟨C, hC, hrel⟩ := hbound k
  obtain ⟨B, _, hB⟩ := ht.eventually_second_moment_le h g
    (fun x => (abs_nonneg _).trans (hmajor x))
  refine ⟨C * B ^ k, ?_⟩
  filter_upwards [hB] with j hj
  exact (hrel (a j) (ht.1.1 j)).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hj k) hC

end ConstructiveQFT.Model.Ising3D.ScalingLimit
