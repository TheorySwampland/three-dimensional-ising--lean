module

public import UniqueCFT.Lattice.Report.PanelChain
public import UniqueCFT.Field.ProfileLimit
import IsingI.Auxiliary

/-! On actual vanishing meshes the filter approaching a prescribed field
is countably generated. Estimates proved on every defining sequence are
therefore valid on a full neighborhood of that field and mesh zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

theorem atField_eq_profile (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw) :
    atField ν p μ =
      𝓝[>] 0 ⊓ comap (lawProfile ∘ normalizedFieldLaw ν p) (𝓝 (lawProfile μ)) := by
  let l := 𝓝[>] 0 ⊓ comap (lawProfile ∘ normalizedFieldLaw ν p) (𝓝 (lawProfile μ))
  have ht : Tendsto (lawProfile ∘ normalizedFieldLaw ν p) l (𝓝 (lawProfile μ)) :=
    tendsto_inf_right tendsto_comap
  have hl : Tendsto (normalizedFieldLaw ν p) l (𝓝 μ) := by
    refine (tendsto_lawProfile_iff ?_).mp ht
    intro a ha
    obtain ⟨k, η, hk, hm⟩ := exists_subsequence_of_tendsto_mesh ν p a (ha.mono_right inf_le_left)
    exact ⟨k, η, hk, hm.2⟩
  exact le_antisymm (le_inf inf_le_left (map_le_iff_le_comap.mp
    ((continuous_lawProfile.tendsto μ).comp tendsto_law_atField)))
    (le_inf inf_le_left (map_le_iff_le_comap.mp hl))

instance : (atField ν p μ).IsCountablyGenerated := by
  rw [atField_eq_profile]
  infer_instance

theorem atField_pos : ∀ᶠ b in atField ν p μ, 0 < b :=
  (show ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin).filter_mono inf_le_left

theorem subsequence_atField {a : ℕ → ℝ} (h : Tendsto a atTop (atField ν p μ))
    (ha : ∀ n, 0 < a n) : IsSubsequentialScalingLimit ν p a μ :=
  ⟨⟨ha, h.mono_right (inf_le_left.trans nhdsWithin_le_nhds)⟩, tendsto_law_atField.comp h⟩

theorem eventually_atField {P : ℝ → Prop}
    (h : ∀ a : ℕ → ℝ, IsSubsequentialScalingLimit ν p a μ → ∀ᶠ n in atTop, P (a n)) :
    ∀ᶠ b in atField ν p μ, P b := by
  by_contra! hn
  obtain ⟨a, ha, hp⟩ := exists_seq_forall_of_frequently (hn.and_eventually atField_pos)
  obtain ⟨n, he⟩ := (h a (subsequence_atField ha (fun n => (hp n).2))).exists
  exact (hp n).1 he

theorem exists_kernel_atField [NeBot (atField ν p μ)] :
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K := by
  obtain ⟨a, ha, hp⟩ := exists_seq_forall_of_frequently (atField_pos
    (ν := ν) (p := p) (μ := μ)).frequently
  exact EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ
    (subsequence_atField ha hp)

end UniqueCFT.Report
end
