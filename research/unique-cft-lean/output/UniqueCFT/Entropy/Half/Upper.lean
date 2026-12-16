module

public import UniqueCFT.Entropy.Half.Bridge
public import UniqueCFT.Entropy.Half.Region
public import UniqueCFT.Entropy.Half.Count

/-! The square experiment costs at most two logarithmic information
estimates. Both are taken in the same finite volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open MeasureTheory Sweep Real

def sampleGain (S : Finset Site → ℝ) (L : ℝ) (ω : Circle × ℂ) :=
  gain S (sites ω (sector L)) (sites ω (square L)) (sites ω (chamber L))

variable {ω : Circle × ℂ} {U : Finset Site} {L d e : ℝ} {F : Finset ℂ}

private theorem finite_tip (ν : ProbabilityMeasure (Site → Bool))
    (hF : Mesh F) (he : 0 ≤ e) (hd : 1 ≤ d) (hL : 0 < L)
    (hb : DiskBudget U (Pinned.profile ν U) (position ω) e d)
    {A B : Finset Site} (hA : A ⊆ U) (hB : B ⊆ U) (hab : Disjoint A B)
    (h : Tipped (position ω) A B (tips L) L) :
    cmi (Pinned.profile ν U ∅) A ∅ B ≤ tipCost F d e * (1 + log (2 + L)) :=
  (Pinned.info_unpinned ν hA hB).trans_le
    (h.info_le (tips_count _) ν hF he hd hL hA hB hab hb)

theorem sampleGain_upper (ν : ProbabilityMeasure (Site → Bool))
    (hF : Mesh F) (he : 0 ≤ e) (hd : 1 ≤ d) (hL : 0 < L)
    (hb : DiskBudget U (Pinned.profile ν U) (position ω) e d)
    (hE : sites ω (chamber L) ⊆ U) :
    sampleGain (finiteEntropy ν U) L ω ≤ 2 * tipCost F d e * (1 + log (2 + L)) := by
  let A := sites ω (sector L)
  let V := sites ω (square L)
  let E := sites ω (chamber L)
  let P := sites ω (upper L)
  let H := sites ω (slit L)
  let Q := V \ (P ∪ H) ∪ (U \ E)
  have hv := (window_square L).bounded
  have hu : Bornology.IsBounded (upper L) := hv.subset Set.inter_subset_left
  have hh : Bornology.IsBounded (slit L) := hv.subset Set.sdiff_subset
  have hc := (window_chamber L).bounded
  have h₁ : A ⊆ P := sites_mono hu (sector_upper L) ω
  have h₂ : P ⊆ V := sites_mono hv Set.inter_subset_left ω
  have h₃ : H ⊆ V := sites_mono hv Set.sdiff_subset ω
  have h₄ : V ⊆ E := sites_mono hc (square_chamber L) ω
  have h₅ : Disjoint P H := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ((mem_sites hh).mp hj).2 (Or.inl ((mem_sites hu).mp hi))
  have hV : V ⊆ U := h₄.trans hE
  have hQ : Q ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hV) Finset.sdiff_subset
  have hPQ : Disjoint P Q := Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right.mono_left Finset.subset_union_left,
      disjoint_sdiff_self_right.mono_left (h₂.trans h₄)⟩
  have hp : Tipped (position ω) P Q (tips L) L := by
    apply upper_tipped (fun _ hi => (mem_sites hu).mp hi)
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨ha,hb'⟩ := Finset.mem_sdiff.mp hi
      right
      by_contra hn
      have hx : position ω i ∉ upper L :=
        fun h => hb' (Finset.mem_union_left _ ((mem_sites hu).mpr h))
      exact hb' (Finset.mem_union_right _ ((mem_sites hh).mpr
        ⟨(mem_sites hv).mp ha, fun h => h.elim hx hn⟩))
    · exact Or.inl fun h => (Finset.mem_sdiff.mp hi).2 ((mem_sites hc).mpr h)
  have ht : Tipped (position ω) H (U \ V) (tips L) L :=
    slit_tipped (fun _ hi => (mem_sites hh).mp hi)
      (fun _ hi hw => (Finset.mem_sdiff.mp hi).2 ((mem_sites hv).mpr hw))
  have hLw := Pinned.law ν U
  have hpur : PureOn (Pinned.profile ν U ∅) U := by
    simpa only [Finset.sdiff_empty] using hLw.pure ∅ (Finset.empty_subset _)
  have hcut := excision (hLw.submodular ∅ (Finset.empty_subset _)) hpur
    h₁ h₂ h₃ h₄ hE h₅
  have hleft := finite_tip ν hF he hd hL hb (h₂.trans hV) hQ hPQ hp
  have hright := finite_tip ν hF he hd hL hb (h₃.trans hV) Finset.sdiff_subset
    (disjoint_sdiff_self_right.mono_left h₃) ht
  have hg : gain (Pinned.profile ν U ∅) A V E = sampleGain (finiteEntropy ν U) L ω := by
    rw [gain,Pinned.profile_unpinned ν hV,
      Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hV),
      Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hE),
      Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hE)]
    rfl
  rw [← hg,mul_assoc,two_mul]
  exact hcut.trans (add_le_add hleft hright)

end UniqueCFT.Entropy.Half
end
