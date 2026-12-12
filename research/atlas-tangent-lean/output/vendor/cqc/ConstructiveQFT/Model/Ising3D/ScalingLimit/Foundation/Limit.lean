module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

/-! Convergence of magnetization field laws and moments through positive meshes. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- Positive meshes tending to zero. An input mesh may revisit a scale. -/
def IsMesh (a : ℕ → ℝ) : Prop :=
  (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 0)

/-- The specified mesh sequence converges in law on the strong Schwartz dual to μ. -/
def IsProbeTangent (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) (μ : FieldLaw) : Prop :=
  IsMesh a ∧ Tendsto (probeFieldLaw ν p ∘ a) atTop (𝓝 μ)

/-- A mixed moment of the smeared fields. -/
def mixedMoment (μ : FieldLaw) {n : ℕ} (f : Fin n → RealTest) : ℝ :=
  ∫ ω, ∏ i, ω (f i) ∂μ.toMeasure

/-- Every mixed moment exists and converges along the given sequence to the moment of μ. -/
def ProbeMomentsConverge (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) (μ : FieldLaw) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure ∧
    (∀ j, Integrable (fun ω : TemperedField => ∏ i, ω (f i)) (probeFieldLaw ν p (a j)).toMeasure) ∧
    Tendsto (fun j => mixedMoment (probeFieldLaw ν p (a j)) f) atTop (𝓝 (mixedMoment μ f))

/-- Weak convergence of the magnetization law as the positive real mesh tends to zero. -/
def IsFullProbeLimit (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (μ : FieldLaw) : Prop :=
  Tendsto (probeFieldLaw ν p) (𝓝[>] 0) (𝓝 μ)

/-- A full limit is attained along every sequence of vanishing positive meshes. -/
theorem IsFullProbeLimit.isProbeTangent {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {μ : FieldLaw} {a : ℕ → ℝ} (h : IsFullProbeLimit ν p μ) (ha : IsMesh a) :
    IsProbeTangent ν p a μ := by
  exact ⟨ha, h.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ha.2, Eventually.of_forall ha.1⟩)⟩

/-- Relative sequential compactness and agreement of tangent laws give a full limit. -/
theorem exists_fullLimit_of_tangent_subsequence_of_unique
    (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (compactness : ∀ a : ℕ → ℝ, IsMesh a →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ IsProbeTangent ν p (a ∘ k) μ)
    (uniqueness : ∀ (a b : ℕ → ℝ) (μ η : FieldLaw),
      IsProbeTangent ν p a μ → IsProbeTangent ν p b η → μ = η) :
    ∃ μ : FieldLaw, IsFullProbeLimit ν p μ := by
  obtain ⟨b, _, hbpos, hbzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨j, μ, _, hμ⟩ := compactness b ⟨hbpos, hbzero⟩
  refine ⟨μ, ?_⟩
  by_contra h
  obtain ⟨U, hU, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨a, ha, havoids⟩ := exists_seq_forall_of_frequently (hbad.and_eventually hpos)
  have hmesh : IsMesh a := ⟨fun n => (havoids n).2, ha.mono_right nhdsWithin_le_nhds⟩
  obtain ⟨k, η, _, hη⟩ := compactness a hmesh
  obtain rfl := uniqueness (a ∘ k) (b ∘ j) η μ hη hμ
  obtain ⟨n, hn⟩ := (hη.2.eventually_mem hU).exists
  exact (havoids (k n)).1 hn

/-- A weak cutoff limit on a mesh filter, with an actual measurable lattice field
at all sufficiently fine cutoffs used in the limit. -/
def IsWeakFieldLimit {ι : Type*} (ν : CriticalState) (l : Filter ι) (a : ι → ℝ)
    (z : ℝ → FieldUnit) (μ : FieldLaw) : Prop :=
  (∀ᶠ i in l, IsMagnetizationAtMesh (a i)) ∧
    Tendsto (fun i => rescaledFieldLaw ν (a i) (z (a i))) l (𝓝 μ)

/-- Law convergence and convergence of all finite mixed Schwartz moments on the same filter. -/
def IsFieldLimit {ι : Type*} (ν : CriticalState) (l : Filter ι) (a : ι → ℝ)
    (z : ℝ → FieldUnit) (μ : FieldLaw) : Prop :=
  IsWeakFieldLimit ν l a z μ ∧ ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ j, ω (f j)) μ.toMeasure ∧
    (∀ᶠ i in l, Integrable (fun ω : TemperedField => ∏ j, ω (f j))
      (rescaledFieldLaw ν (a i) (z (a i))).toMeasure) ∧
    Tendsto (fun i => mixedMoment (rescaledFieldLaw ν (a i) (z (a i))) f) l (𝓝 (mixedMoment μ f))

/-- At least one vanishing mesh sequence and its field units give this weak limit law. -/
def IsWeakTangent (ν : CriticalState) (μ : FieldLaw) : Prop :=
  ∃ (a : ℕ → ℝ) (z : ℝ → FieldUnit), IsMesh a ∧ IsWeakFieldLimit ν atTop a z μ

/-- The magnetization field is nonzero with positive probability under this law. -/
def IsNonzeroLaw (μ : FieldLaw) : Prop :=
  μ.toMeasure ≠ Measure.dirac (0 : TemperedField)

/-- The second law is obtained from the first by a single positive change of field units. -/
def EqualUpToFieldUnits (μ η : FieldLaw) : Prop :=
  ∃ c : FieldUnit, η = μ.map (fun ω : TemperedField => (c : ℝ) • ω)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
