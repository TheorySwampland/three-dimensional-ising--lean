module

public import UniqueCFT.Field.ProfileLimit
public import UniqueCFT.Selection.Cluster
import IsingI.Moments

/-! Variance-normalized critical Ising laws as a metric orbit at logarithmic
time. Arbitrary positive real meshes are covered by the inverse time change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Topology QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Selection

/-- At logarithmic time t the lattice spacing is exp(−t). -/
def magneticOrbit (ν : CriticalState) (p : NormalizationTest) (t : ℝ) : LawProfile :=
  lawProfile (normalizedFieldLaw ν p (Real.exp (-t)))

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {x : LawProfile} {t : ℕ → ℝ}

/-- Late times always give positive vanishing meshes. -/
theorem vanishingMesh_of_time (ht : Tendsto t atTop atTop) :
    IsVanishingMesh (fun j => Real.exp (-(t j))) :=
  ⟨fun _ => Real.exp_pos _, Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)⟩

/-- A weak limit on the time sequence is equivalent to convergence of
the metric orbit on that same sequence. -/
theorem isSubsequentialScalingLimit_iff_magneticOrbit (ht : Tendsto t atTop atTop) :
    IsSubsequentialScalingLimit ν p (fun j => Real.exp (-(t j))) μ ↔
      Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ)) :=
  isSubsequentialScalingLimit_iff_profile (vanishingMesh_of_time ht)

/-- The orbit has compact tails by the all-mesh compactness theorem of Ising I. -/
theorem magneticOrbit_compactTail (ν : CriticalState) (p : NormalizationTest) :
    CompactTail (magneticOrbit ν p) := by
  intro t ht
  obtain ⟨k, η, hk, hη⟩ := IsingI.exists_weakly_convergent_subsequence ν p _
    (vanishingMesh_of_time ht)
  exact ⟨k, lawProfile η, hk, (continuous_lawProfile.tendsto η).comp hη.2⟩

/-- A limit of metric observations along the specified real times lifts to
a weak field-law limit on the full specified sequence of meshes. -/
theorem exists_law_of_magneticOrbit_tendsto
    (ht : Tendsto t atTop atTop) (hx : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 x)) :
    ∃ μ : FieldLaw, IsSubsequentialScalingLimit ν p (fun j => Real.exp (-(t j))) μ ∧
      lawProfile μ = x := by
  obtain ⟨k, μ, hk, hμ⟩ := IsingI.exists_weakly_convergent_subsequence ν p _
    (vanishingMesh_of_time ht)
  have he : lawProfile μ = x := tendsto_nhds_unique
    ((continuous_lawProfile.tendsto μ).comp hμ.2) (hx.comp hk.tendsto_atTop)
  exact ⟨μ, (isSubsequentialScalingLimit_iff_magneticOrbit ht).mpr (he.symm ▸ hx), he⟩

/-- The orbit's limiting states are exactly the profiles of all actual
variance-normalized subsequential limits. -/
theorem mem_clusterSet_magneticOrbit_iff :
    x ∈ clusterSet (magneticOrbit ν p) ↔
      ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧ lawProfile μ = x := by
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨_, exists_law_of_magneticOrbit_tendsto ht hx⟩
  · rintro ⟨a, η, hη, rfl⟩
    have ha : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hη.1.2, Eventually.of_forall hη.1.1⟩
    refine ⟨fun j => -Real.log (a j),
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ha), ?_⟩
    apply Tendsto.congr _ ((continuous_lawProfile.tendsto η).comp hη.2)
    intro j
    simp only [magneticOrbit, Function.comp_apply, neg_neg, Real.exp_log (hη.1.1 j)]

/-- The full real-time and positive-mesh parameterizations have the same
metric limits. -/
theorem tendsto_magneticOrbit_iff :
    Tendsto (magneticOrbit ν p) atTop (𝓝 x) ↔
      Tendsto (lawProfile ∘ normalizedFieldLaw ν p) (𝓝[>] 0) (𝓝 x) := by
  constructor
  · intro h
    have ht : Tendsto (fun a : ℝ => -Real.log a) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    apply Tendsto.congr' _ (h.comp ht)
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [Function.comp_apply, magneticOrbit, neg_neg, Real.exp_log (show 0 < a from ha)]
  · exact fun h => h.comp (Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot)

/-- The full law can equally be selected in the metric orbit. -/
theorem isFullScalingLimit_iff_magneticOrbit :
    IsFullScalingLimit ν p μ ↔ Tendsto (magneticOrbit ν p) atTop (𝓝 (lawProfile μ)) :=
  isFullScalingLimit_iff_profile.trans tendsto_magneticOrbit_iff.symm

/-- Uniqueness of the cluster point suffices for full weak convergence on
all positive spacings. -/
theorem exists_full_limit_of_cluster_subsingleton
    (hu : (clusterSet (magneticOrbit ν p)).Subsingleton) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ := by
  obtain ⟨_, hx⟩ := (magneticOrbit_compactTail ν p).tendsto_of_subsingleton hu
  obtain ⟨μ, hμ, _⟩ := exists_limit_of_profile (tendsto_magneticOrbit_iff.mp hx)
  exact ⟨μ, hμ⟩

/-- The converse uses only the uniqueness of metric limits. -/
theorem cluster_subsingleton_of_full_limit (hl : IsFullScalingLimit ν p μ) :
    (clusterSet (magneticOrbit ν p)).Subsingleton := by
  have h := isFullScalingLimit_iff_magneticOrbit.mp hl
  rintro _ ⟨t, ht, hx⟩ _ ⟨s, hs, hy⟩
  exact (tendsto_nhds_unique hx (h.comp ht)).trans (tendsto_nhds_unique (h.comp hs) hy)

end UniqueCFT
end
