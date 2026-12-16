module

public import UniqueCFT.Analysis.Rigidity.Ward.BoundaryControl
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Chart

/-! A compact set of distinct configurations admits one common
punctured neighborhood for the inserted point. The uniform bound
on this set thus gives a local expansion with continuous channels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config separation extend place continuous_extend)
open Profile.Short (insertAt radius_insert full_covered)

variable {ι α E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : α → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {Z : ∀ j, Position → W j} {L : ∀ j, Config ι → W j →L[ℝ] V}
    {K : Kernel (Option ι) E V} {S : Set (Config ι)}
    {w : E} {v : ι → E} {i : ι}

theorem LocalExpansion.of_uniform (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (hk : RegularKernel K) (hc : ∀ j, ContinuousOn (Z j) {z | z ≠ 0})
    (h : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ S,
      ∀ z : Position, 0 < ‖z‖ → ‖z‖ < r →
        ‖nearby K w v i x z - ∑ j, L j x (Z j z)‖ ≤ C) :
    LocalExpansion S (nearby K w v i) L Z := by
  obtain ⟨r,C,hr,hC,he⟩ := h
  obtain ⟨ρ,_,hρ,_,hb⟩ := full_covered i hS hδ
  refine ⟨hc,min r ρ,C,lt_min hr hρ,hC,fun x hx => ⟨?_,fun z hz hz' =>
    he x hx z hz (lt_min_iff.mp hz').1⟩⟩
  have ht : Continuous (insertAt i x) :=
    (continuous_extend x).comp (continuous_const.add continuous_id')
  refine (hk (extendSlots v w)).continuousOn.comp ht.continuousOn ?_
  intro z hz
  have hd : dist (Profile.drop (insertAt i x z)) x ≤ ρ := by
    change dist x x ≤ ρ
    rw [dist_self]
    exact hρ.le
  have h₀ : Profile.Short.radius i (insertAt i x z) ≤ ρ := by
    rw [radius_insert]
    exact (lt_min_iff.mp hz.2).2.le
  exact (show 0 < Profile.Short.radius i (insertAt i x z) from
    (radius_insert i x z).symm ▸ hz.1).trans_le (hb x hx _ hd h₀).2

end UniqueCFT.Rigidity.Ward
end
