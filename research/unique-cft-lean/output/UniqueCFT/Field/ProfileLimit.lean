module

public import UniqueCFT.Field.Profile
import IsingI.Moments

/-! Weak convergence and metric convergence of Hermite profiles coincide
on the variance-normalized cutoff family, by relative sequential compactness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Topology QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

section Transfer

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → FieldLaw}

/-- A continuous injection reflects convergence on a family whose sequences
approaching the given filter have weakly convergent subsequences. -/
theorem tendsto_lawProfile_iff {μ : FieldLaw}
    (hc : ∀ a : ℕ → ι, Tendsto a atTop l →
      ∃ (k : ℕ → ℕ) (η : FieldLaw), StrictMono k ∧ Tendsto (Y ∘ a ∘ k) atTop (𝓝 η)) :
    Tendsto (lawProfile ∘ Y) l (𝓝 (lawProfile μ)) ↔ Tendsto Y l (𝓝 μ) := by
  refine ⟨fun h => tendsto_of_subseq_tendsto fun a ha => ?_,
    fun h => (continuous_lawProfile.tendsto μ).comp h⟩
  obtain ⟨k, η, hk, hη⟩ := hc a ha
  have he : lawProfile η = lawProfile μ :=
    tendsto_nhds_unique ((continuous_lawProfile.tendsto η).comp hη)
      (h.comp (ha.comp hk.tendsto_atTop))
  obtain rfl := injective_lawProfile he
  exact ⟨k, hη⟩

/-- Every profile cluster point is realized by an actual weak limit.
The converse uses only continuity of the profile map. -/
theorem mapClusterPt_lawProfile_iff {y : LawProfile}
    (hc : ∀ a : ℕ → ι, Tendsto a atTop l →
      ∃ (k : ℕ → ℕ) (η : FieldLaw), StrictMono k ∧ Tendsto (Y ∘ a ∘ k) atTop (𝓝 η)) :
    MapClusterPt y l (lawProfile ∘ Y) ↔
      ∃ μ : FieldLaw, MapClusterPt μ l Y ∧ lawProfile μ = y := by
  constructor
  · intro h
    obtain ⟨a, hp, ha⟩ := h.exists_seq_tendsto
    obtain ⟨k, μ, hk, hμ⟩ := hc a ha
    exact ⟨μ, MapClusterPt.of_comp (ha.comp hk.tendsto_atTop) hμ.mapClusterPt,
      tendsto_nhds_unique ((continuous_lawProfile.tendsto μ).comp hμ)
        (hp.comp hk.tendsto_atTop)⟩
  · rintro ⟨μ, h, rfl⟩
    exact h.continuousAt_comp continuous_lawProfile.continuousAt

end Transfer

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {y : LawProfile}

/-- Removing a finite prefix makes every spacing positive. -/
private theorem mesh_tail (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ IsVanishingMesh (a ∘ s) := by
  obtain ⟨h, hp⟩ := tendsto_nhdsWithin_iff.mp ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  exact ⟨fun n => n + N, fun _ _ hlt => Nat.add_lt_add_right hlt N,
    fun n => hN _ (Nat.le_add_left N n), h.comp (tendsto_add_atTop_nat N)⟩

/-- Every sequence approaching mesh zero from above admits a weakly
convergent subsequence with strictly positive spacings throughout. -/
theorem exists_subsequence_of_tendsto_mesh (ν : CriticalState) (p : NormalizationTest)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ IsSubsequentialScalingLimit ν p (a ∘ k) μ := by
  obtain ⟨s, hs, hm⟩ := mesh_tail ha
  obtain ⟨k, η, hk, ht⟩ := IsingI.exists_weakly_convergent_subsequence ν p _ hm
  exact ⟨s ∘ k, η, hs.comp hk, ht⟩

/-- Profile convergence on the original mesh is equivalent to weak convergence
on that mesh, even if its spacings oscillate. -/
theorem isSubsequentialScalingLimit_iff_profile (ha : IsVanishingMesh a) :
    IsSubsequentialScalingLimit ν p a μ ↔
      Tendsto (lawProfile ∘ normalizedFieldLaw ν p ∘ a) atTop (𝓝 (lawProfile μ)) := by
  rw [IsSubsequentialScalingLimit, and_iff_right ha]
  symm
  apply tendsto_lawProfile_iff
  intro b hb
  obtain ⟨k, η, hk, ht⟩ := IsingI.exists_weakly_convergent_subsequence ν p (a ∘ b)
    ⟨fun j => ha.1 _, ha.2.comp hb⟩
  exact ⟨k, η, hk, ht.2⟩

/-- Full convergence is measured by the profile metric. -/
theorem isFullScalingLimit_iff_profile :
    IsFullScalingLimit ν p μ ↔
      Tendsto (lawProfile ∘ normalizedFieldLaw ν p) (𝓝[>] 0) (𝓝 (lawProfile μ)) := by
  symm
  apply tendsto_lawProfile_iff
  intro b hb
  obtain ⟨k, η, hk, ht⟩ := exists_subsequence_of_tendsto_mesh ν p b hb
  exact ⟨k, η, hk, ht.2⟩

/-- A cluster point of cutoff profiles is exactly the profile of a
subsequential scaling limit. In particular there are no extra points in
the metric description of the tangent set. -/
theorem mapClusterPt_normalized_profile_iff :
    MapClusterPt y (𝓝[>] 0) (lawProfile ∘ normalizedFieldLaw ν p) ↔
      ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧ lawProfile μ = y := by
  constructor
  · intro h
    obtain ⟨a, hp, ha⟩ := h.exists_seq_tendsto
    obtain ⟨k, η, hk, ht⟩ := exists_subsequence_of_tendsto_mesh ν p a ha
    exact ⟨a ∘ k, η, ht, tendsto_nhds_unique
      ((continuous_lawProfile.tendsto η).comp ht.2) (hp.comp hk.tendsto_atTop)⟩
  · rintro ⟨a, μ, ht, rfl⟩
    have ha : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht.1.2, Eventually.of_forall ht.1.1⟩
    exact MapClusterPt.of_comp ha ((continuous_lawProfile.tendsto μ).comp ht.2).mapClusterPt

/-- Convergence to any point of the profile space lifts to an actual field
law without having to construct that law first. -/
theorem exists_limit_of_profile
    (h : Tendsto (lawProfile ∘ normalizedFieldLaw ν p) (𝓝[>] 0) (𝓝 y)) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧ lawProfile μ = y := by
  obtain ⟨_, μ, _, rfl⟩ := mapClusterPt_normalized_profile_iff.mp h.mapClusterPt
  exact ⟨μ, isFullScalingLimit_iff_profile.mpr h, rfl⟩

end UniqueCFT
end
