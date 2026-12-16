module

public import UniqueCFT.Model.OrbitStability
public import UniqueCFT.Selection.Connected

/-! The topology of the actual tangent set. The Hermite profile map need
not be a global embedding on all field laws. On the tangent set one can
lift limits by approximating each tangent and one weak observable together
on a diagonal sequence of positive lattice spacings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Topology MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Selection

/-- All variance-normalized weak limits at a fixed probe. -/
def magneticLimitSet (ν : CriticalState) (p : NormalizationTest) : Set FieldLaw :=
  {μ | ∃ a : ℕ → ℝ, IsSubsequentialScalingLimit ν p a μ}

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

/-- The entire orbit cluster set is realized by genuine field laws. -/
theorem image_magneticLimitSet (ν : CriticalState) (p : NormalizationTest) :
    lawProfile '' magneticLimitSet ν p = clusterSet (magneticOrbit ν p) := by
  ext x
  rw [mem_clusterSet_magneticOrbit_iff]
  constructor
  · rintro ⟨η, ⟨a, h⟩, he⟩
    exact ⟨a, η, h, he⟩
  · rintro ⟨a, η, h, he⟩
    exact ⟨η, ⟨a, h⟩, he⟩

/-- Choose one late observation for each tangent, simultaneously approximating
its profile and any observable that transfers along convergent meshes. -/
private theorem approximate_by_mesh {E : Type*} [PseudoMetricSpace E]
    {u : ℕ → FieldLaw} (hu : ∀ j, u j ∈ magneticLimitSet ν p)
    {g : ℝ → E} {f : FieldLaw → E}
    (hf : ∀ {a : ℕ → ℝ} {η : FieldLaw}, IsSubsequentialScalingLimit ν p a η →
      Tendsto (g ∘ a) atTop (𝓝 (f η))) :
    ∃ a : ℕ → ℝ, IsVanishingMesh a ∧
      Tendsto (fun j => dist (lawProfile (u j))
        (lawProfile (normalizedFieldLaw ν p (a j)))) atTop (𝓝 0) ∧
      Tendsto (fun j => dist (g (a j)) (f (u j))) atTop (𝓝 0) := by
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he (j : ℕ) : ∃ a : ℝ, 0 < a ∧ a < ε j ∧
      dist (lawProfile (u j)) (lawProfile (normalizedFieldLaw ν p a)) < ε j ∧
      dist (g a) (f (u j)) < ε j := by
    obtain ⟨b, hb⟩ := hu j
    have hp' := Metric.tendsto_nhds.mp ((continuous_lawProfile.tendsto _).comp hb.2) _ (hp j)
    have hf' := Metric.tendsto_nhds.mp (hf hb) _ (hp j)
    obtain ⟨k, h₁, h₂, h₃⟩ := ((hb.1.2.eventually_lt_const (hp j)).and (hp'.and hf')).exists
    exact ⟨b k, hb.1.1 k, h₁, by rw [dist_comm]; exact h₂, h₃⟩
  choose a ha hb hc hd using he
  exact ⟨a, ⟨ha, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun j => (ha j).le) (fun j => (hb j).le)⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => dist_nonneg) (fun j => (hc j).le),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => dist_nonneg) (fun j => (hd j).le)⟩

/-- Any observable that converges along every defining sequence of a
tangent is sequentially continuous for convergent tangent profiles. -/
theorem tendsto_on_magnetic_profiles {E : Type*} [PseudoMetricSpace E]
    {g : ℝ → E} {f : FieldLaw → E}
    (hf : ∀ {a : ℕ → ℝ} {η : FieldLaw}, IsSubsequentialScalingLimit ν p a η →
      Tendsto (g ∘ a) atTop (𝓝 (f η)))
    {u : ℕ → FieldLaw} (hu : ∀ j, u j ∈ magneticLimitSet ν p)
    (hp : Tendsto (lawProfile ∘ u) atTop (𝓝 (lawProfile μ))) :
    Tendsto (f ∘ u) atTop (𝓝 (f μ)) := by
  obtain ⟨a, ha, h₁, h₂⟩ := approximate_by_mesh hu hf
  have hm : IsSubsequentialScalingLimit ν p a μ :=
    (isSubsequentialScalingLimit_iff_profile ha).mpr (hp.congr_dist h₁)
  exact (hf hm).congr_dist h₂

/-- Convergence of tangent profiles detects convergence of the corresponding
laws on the strong dual. No countability assumption on that dual is needed. -/
theorem tendsto_of_magneticLimitSet_profile {u : ℕ → FieldLaw}
    (hu : ∀ j, u j ∈ magneticLimitSet ν p)
    (hp : Tendsto (lawProfile ∘ u) atTop (𝓝 (lawProfile μ))) : Tendsto u atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F (η : FieldLaw) := ∫ ω, f ω ∂η.toMeasure
  have hf : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  exact tendsto_on_magnetic_profiles (g := F ∘ normalizedFieldLaw ν p) (f := F)
    (fun {_ η} h => (hf.tendsto η).comp h.2) hu hp

/-- Bijective restriction of the profile map to actual limits. -/
def magneticProfileEquiv (ν : CriticalState) (p : NormalizationTest) :
    magneticLimitSet ν p ≃ clusterSet (magneticOrbit ν p) :=
  Equiv.ofBijective (fun μ => ⟨lawProfile μ.val,
    (image_magneticLimitSet ν p) ▸ Set.mem_image_of_mem lawProfile μ.property⟩) (by
      constructor
      · intro μ η h
        exact Subtype.ext (injective_lawProfile (congrArg Subtype.val h))
      · rintro ⟨y, hy⟩
        rw [← image_magneticLimitSet] at hy
        obtain ⟨μ, hm, he⟩ := hy
        exact ⟨⟨μ, hm⟩, Subtype.ext he⟩)

/-- The profile map restricts to a homeomorphism from actual field-law
limits onto the metric cluster set. -/
def magneticProfileHomeomorph (ν : CriticalState) (p : NormalizationTest) :
    magneticLimitSet ν p ≃ₜ clusterSet (magneticOrbit ν p) where
  toEquiv := magneticProfileEquiv ν p
  continuous_toFun := (continuous_lawProfile.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    let e := magneticProfileEquiv ν p
    apply continuous_iff_seqContinuous.mpr
    intro u x hu
    apply tendsto_subtype_rng.mpr
    apply tendsto_of_magneticLimitSet_profile (ν := ν) (p := p) (fun j => (e.symm (u j)).property)
    have he (y) : lawProfile (e.symm y).val = y.val :=
      congrArg Subtype.val (e.apply_symm_apply y)
    change Tendsto (fun j => lawProfile (e.symm (u j)).val) atTop (𝓝 (lawProfile (e.symm x).val))
    simp only [he]
    exact tendsto_subtype_rng.mp hu

@[simp] theorem magneticProfileHomeomorph_apply (u : magneticLimitSet ν p) :
    (magneticProfileHomeomorph ν p u).val = lawProfile u.val := rfl

/-- A cutoff observable with the prescribed limit along every convergent
mesh defines a continuous function on the actual tangent set. -/
theorem continuousOn_magneticLimitSet_of_mesh {E : Type*} [PseudoMetricSpace E]
    {g : ℝ → E} {f : FieldLaw → E}
    (hf : ∀ {a : ℕ → ℝ} {η : FieldLaw}, IsSubsequentialScalingLimit ν p a η →
      Tendsto (g ∘ a) atTop (𝓝 (f η))) : ContinuousOn f (magneticLimitSet ν p) := by
  let := (magneticProfileHomeomorph ν p).isInducing.firstCountableTopology
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hu
  exact tendsto_on_magnetic_profiles hf (u := fun n => (u n).val) (fun n => (u n).property)
    ((continuous_lawProfile.tendsto x.val).comp (tendsto_subtype_rng.mp hu))

/-- The set of actual limits is compact for weak convergence on the strong dual. -/
theorem magneticLimitSet_compact (ν : CriticalState) (p : NormalizationTest) :
    IsCompact (magneticLimitSet ν p) := by
  let := isCompact_iff_compactSpace.mp (magneticOrbit_compactTail ν p).cluster_compact
  exact isCompact_iff_compactSpace.mpr (magneticProfileHomeomorph ν p).symm.compactSpace

/-- Arbitrary real meshes give a connected set of limit laws. -/
theorem magneticLimitSet_connected (ν : CriticalState) (p : NormalizationTest) :
    IsConnected (magneticLimitSet ν p) := by
  let := isConnected_iff_connectedSpace.mp
    ((magneticOrbit_compactTail ν p).cluster_connected (magneticOrbit_stableTail ν p))
  let e := (magneticProfileHomeomorph ν p).symm
  exact isConnected_iff_connectedSpace.mpr (e.surjective.connectedSpace e.continuous)

/-- Countably many possible limit laws already force a single full limit. -/
theorem exists_full_limit_of_countable_tangents (hc : (magneticLimitSet ν p).Countable) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ := by
  apply exists_full_limit_of_cluster_subsingleton
  exact (magneticOrbit_compactTail ν p).cluster_subsingleton_of_countable
    (magneticOrbit_stableTail ν p) ((image_magneticLimitSet ν p) ▸ hc.image lawProfile)

end UniqueCFT
end
