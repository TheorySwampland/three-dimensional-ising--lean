module

public import UniqueCFT.Entropy.Half.Line
public import UniqueCFT.Entropy.Half.Order
public import UniqueCFT.Entropy.Half.Upper

/-! Order all sites of the sector by their arrival slopes. At a probe
site the forward and backward histories lie inside the two explicit
planar regions. The ordering can break ties arbitrarily. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Set MeasureTheory Sweep

variable {L : ℝ} {S : Finset Site → ℝ} {M : ℝ}

def reading (S : Finset Site → ℝ) (L : ℝ) (a : Circle) (z : ℂ) : ℝ :=
  Repair.score S (past L z) a z + Repair.score S (future L z) a z

private theorem placement (ht : TranslationInvariant S)
    {K : Set ℂ} (hk : Window K) (ω : Circle × ℂ) (i : Site) :
    Repair.score S K ω.1 (position ω i) = increment S i ((sites ω K).erase i) := by
  rw [← Repair.shift_env hk]
  simpa only [Repair.score, zero_add] using
    (ht.increment_add i 0 (Repair.environment K ω.1 (position ω i))).symm

private theorem earlier_past (ω : Circle × ℂ) (i : Site) (hi : position ω i ∈ sector L)
    {T : Finset Site} (hx : T ⊆ earlierOrTied (slope ∘ position ω) (sites ω (sector L)) i) :
    sites ω (square L) \ sites ω (sector L) ∪ T ⊆ (sites ω (past L (position ω i))).erase i := by
  have hs := (window_sector L).bounded
  have hv := (window_square L).bounded
  have hp := (window_past L (position ω i)).bounded
  intro j hj
  rcases Finset.mem_union.mp hj with h | h
  · obtain ⟨hv',hn⟩ := Finset.mem_sdiff.mp h
    refine Finset.mem_erase.mpr ⟨fun he => hn (he.symm ▸ (mem_sites hs).mpr hi), ?_⟩
    exact (mem_sites hp).mpr (past_mem hi ((mem_sites hv).mp hv')
      (fun ha => (hn ((mem_sites hs).mpr ha)).elim))
  · obtain ⟨he,hy⟩ := Finset.mem_filter.mp (hx h)
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp he
    exact Finset.mem_erase.mpr ⟨hne,(mem_sites hp).mpr
      (past_mem hi ((mem_sites hs).mp ha).1 (fun _ => hy))⟩

private theorem later_future (ω : Circle × ℂ) (i : Site) (hi : position ω i ∈ sector L)
    {T : Finset Site} (hx : earlier (slope ∘ position ω) (sites ω (sector L)) i ⊆ T) :
    sites ω (chamber L) \ insert i (sites ω (square L) \ sites ω (sector L) ∪ T) ⊆
      (sites ω (future L (position ω i))).erase i := by
  have hv := (window_square L).bounded
  have hp := (window_future L (position ω i)).bounded
  intro j hj
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hj
  have h₁ : j ∉ sites ω (square L) \ sites ω (sector L) :=
    fun h => hn (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have h₂ : j ∉ T := fun h => hn (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  apply Finset.mem_erase.mpr
  refine ⟨fun h => hn (Finset.mem_insert.mpr (Or.inl h)), (mem_sites hp).mpr
    (future_mem hi ((mem_sites (window_chamber L).bounded).mp he) ?_)⟩
  intro hw
  have hA : j ∈ sites ω (sector L) := by
    by_contra h
    exact h₁ (Finset.mem_sdiff.mpr ⟨(mem_sites hv).mpr hw,h⟩)
  exact le_of_not_gt (fun h => h₂ (hx (Finset.mem_filter.mpr ⟨hA,h⟩)))

theorem sweep (hs : Submodular S) (ht : TranslationInvariant S) (hb : SiteBound S M)
    (he : ExteriorDecay S) (L : ℝ) (ω : Circle × ℂ) :
    scoreSum (reading S L) (probe L) ω ≤ sampleGain S L ω := by
  have hj := sites_mono (window_sector L).bounded (probe_sector L) ω
  have ha := sites_mono (window_square L).bounded (show sector L ⊆ square L from
    inter_subset_left) ω
  have hv := sites_mono (window_chamber L).bounded (square_chamber L) ω
  apply sweep_lower (weak hs ht hb he) hj ha hv (slope ∘ position ω)
    (fun i => reading S L ω.1 (position ω i))
  intro i hi T h₁ h₂
  have hi' := (mem_sites (window_sector L).bounded).mp (hj hi)
  rw [reading,placement ht (window_past L _),placement ht (window_future L _)]
  exact add_le_add (hs.increment_antitone (earlier_past ω i hi' h₂)
    (Finset.notMem_erase _ _)) (hs.increment_antitone (later_future ω i hi' h₁)
      (Finset.notMem_erase _ _))

end UniqueCFT.Entropy.Half
end
