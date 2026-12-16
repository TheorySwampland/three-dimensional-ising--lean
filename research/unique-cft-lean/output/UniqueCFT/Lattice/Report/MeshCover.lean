module

public import UniqueCFT.Lattice.Report.AtField

/-! Finite selection over all fine meshes, using only the compactness
of normalized tangent laws and their faithful metric profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Classical

variable (ν : CriticalState) (p : NormalizationTest)

/-- Metric images of all actual limits at this normalization. -/
def profiles : Set LawProfile :=
  {x | ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧ lawProfile μ = x}

theorem profiles_compact : IsCompact (profiles ν p) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  obtain ⟨ε, _, he, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hm (j : ℕ) : ∃ b : ℝ, 0 < b ∧ b < ε j ∧
      dist (lawProfile (normalizedFieldLaw ν p b)) (x j) < ε j := by
    obtain ⟨a, μ, h, heq⟩ := hx j
    have hl := Metric.tendsto_nhds.mp ((continuous_lawProfile.tendsto μ).comp h.2) _ (he j)
    obtain ⟨k, hk, hd⟩ := ((h.1.2.eventually_lt_const (he j)).and hl).exists
    exact ⟨a k, h.1.1 k, hk, heq ▸ hd⟩
  choose b hb hl hd using hm
  have h₀ : Tendsto b atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun j => (hb j).le) (fun j => (hl j).le) ht, .of_forall hb⟩
  obtain ⟨k, μ, hk, hμ⟩ := exists_subsequence_of_tendsto_mesh ν p b h₀
  refine ⟨lawProfile μ, ⟨b ∘ k, μ, hμ, rfl⟩, k, hk, ?_⟩
  exact ((continuous_lawProfile.tendsto μ).comp hμ.2).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun j => (hd (k j)).le) (ht.comp hk.tendsto_atTop))

theorem eventually_in_cover {U : Set LawProfile} (ho : IsOpen U)
    (h : profiles ν p ⊆ U) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), lawProfile (normalizedFieldLaw ν p a) ∈ U := by
  by_contra! hn
  obtain ⟨a, ha, hb⟩ := exists_seq_forall_of_frequently hn
  obtain ⟨k, μ, _, hμ⟩ := exists_subsequence_of_tendsto_mesh ν p a ha
  have hU : lawProfile μ ∈ U := h ⟨a ∘ k, μ, hμ, rfl⟩
  obtain ⟨n, hn⟩ := (((continuous_lawProfile.tendsto μ).comp hμ.2).eventually
    (ho.mem_nhds hU)).exists
  exact hb (k n) hn

/-- Any choices valid on tangent neighborhoods have a finite subfamily
covering every sufficiently small positive real mesh. -/
theorem finite_mesh_cover {W : Type*} (P : W → ℝ → Prop)
    (h : ∀ μ : FieldLaw, NeBot (atField ν p μ) → ∃ w : W, ∀ᶠ a in atField ν p μ, P w a) :
    ∃ s : Finset W,
      (∀ μ : FieldLaw, NeBot (atField ν p μ) → ∃ w ∈ s, ∀ᶠ a in atField ν p μ, P w a) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ w ∈ s, P w a := by
  let K := profiles ν p
  let Y := lawProfile ∘ normalizedFieldLaw ν p
  have he (x : K) : ∃ (w : W) (U : Set LawProfile), IsOpen U ∧ x.val ∈ U ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), Y a ∈ U → P w a := by
    obtain ⟨a, μ, hμ, heq⟩ := x.property
    obtain ⟨w, hw⟩ := h μ (tendsto_atField hμ).neBot
    rw [atField_eq_profile, eventually_inf] at hw
    obtain ⟨s, hs, t, ⟨V, hv, hvt⟩, hall⟩ := hw
    obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hv
    refine ⟨w, U, ho, heq ▸ hu, ?_⟩
    filter_upwards [hs] with b hb hy
    exact hall b ⟨hb, hvt (hU hy)⟩
  choose w U ho hx hp using he
  have hcov : K ⊆ ⋃ x, U x := fun x hh => Set.mem_iUnion.mpr ⟨⟨x,hh⟩, hx ⟨x,hh⟩⟩
  obtain ⟨s, hs⟩ := (profiles_compact ν p).elim_finite_subcover U ho hcov
  refine ⟨s.image w, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨a, ha, ha'⟩ := exists_seq_forall_of_frequently
      (atField_pos (ν := ν) (p := p) (μ := μ)).frequently
    have hu : lawProfile μ ∈ K := ⟨a, μ, subsequence_atField ha ha', rfl⟩
    obtain ⟨x, hx', hU⟩ := Set.mem_iUnion₂.mp (hs hu)
    refine ⟨w x, Finset.mem_image_of_mem _ hx', ?_⟩
    have hY : Tendsto Y (atField ν p μ) (𝓝 (lawProfile μ)) :=
      (continuous_lawProfile.tendsto μ).comp tendsto_law_atField
    filter_upwards [(hp x).filter_mono inf_le_left, hY.eventually ((ho x).mem_nhds hU)]
      with b hb hU'
    exact hb hU'
  filter_upwards [eventually_in_cover ν p (isOpen_biUnion fun x _ => ho x) hs,
    (eventually_all_finset s).mpr (fun x _ => hp x)] with b hb hb'
  obtain ⟨x, hxs, hu⟩ := Set.mem_iUnion₂.mp hb
  exact ⟨w x, Finset.mem_image_of_mem _ hxs, hb' x hxs hu⟩

end UniqueCFT.Report
end
