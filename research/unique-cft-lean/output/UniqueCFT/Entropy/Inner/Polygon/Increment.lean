module

public import UniqueCFT.Entropy.Inner.Polygon.Root

/-! A finite-difference lower bound for the entropy increment gap.
Only roots on the designated portion of the new front are kept. An
arbitrary common order suffices because each increment is bounded
using the entire new region on one side and the old one on the other. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

section Finite
variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ} {A B C T : Finset ι}

theorem increment_gap (h : Submodular S) (he : B ∩ C = A) (ht : T ⊆ B \ A) :
    (∑ i ∈ T, (increment S i (B.erase i) - increment S i (C.erase i))) ≤
      S B - S A - (S (B ∪ C) - S C) := by
  have ha : A ⊆ B := he ▸ Finset.inter_subset_left
  have hc : A ⊆ C := he ▸ Finset.inter_subset_right
  let D := B \ A
  obtain ⟨H, hH, hsum⟩ := exists_sweep_order (fun _ : ι => (0:ℕ)) D
  have hb : A ∪ D = B := Finset.union_sdiff_of_subset ha
  have hd : C ∪ D = B ∪ C := by
    calc
      _ = C ∪ (A ∪ D) := by rw [← Finset.union_assoc, Finset.union_eq_left.mpr hc]
      _ = _ := by rw [hb, Finset.union_comm]
  have h₁ := hsum S A
  have h₂ := hsum S C
  rw [hb] at h₁
  rw [hd] at h₂
  rw [h₁,h₂,← Finset.sum_sub_distrib]
  have hi (i : ι) (hi : i ∈ D) : i ∉ C := by
    obtain ⟨hib, hia⟩ := Finset.mem_sdiff.mp hi
    exact fun hic => hia (he ▸ Finset.mem_inter.mpr ⟨hib,hic⟩)
  have hp (i : ι) (hi : i ∈ D) : H i ⊆ D.erase i :=
    fun _ hj => (Finset.mem_filter.mp ((hH i hi).2 hj)).1
  have hn (i : ι) (hit : i ∈ D) : i ∉ C ∪ H i :=
    fun hm => (Finset.mem_union.mp hm).elim (hi i hit) fun hh =>
      Finset.notMem_erase i D (hp i hit hh)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ht ?_)
  · refine Finset.sum_le_sum fun i hit => ?_
    have hD := ht hit
    have hm : A ∪ H i ⊆ B.erase i := by
      intro j hj
      rcases Finset.mem_union.mp hj with hja | hjh
      · exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp hD).2 (e ▸ hja),ha hja⟩
      obtain ⟨hji,hjd⟩ := Finset.mem_erase.mp (hp i hD hjh)
      exact Finset.mem_erase.mpr ⟨hji,(Finset.mem_sdiff.mp hjd).1⟩
    rw [Finset.erase_eq_of_notMem (hi _ hD)]
    exact sub_le_sub (h.increment_antitone hm (Finset.notMem_erase _ _))
      (h.increment_antitone Finset.subset_union_left (hn _ hD))
  · intro i hi' _
    exact sub_nonneg.mpr (h.increment_antitone
      (Finset.union_subset_union hc (Finset.Subset.refl _)) (hn i hi'))

end Finite

variable {S : Finset Site → ℝ} {M : ℝ} {A B C T : Set ℂ}

theorem integral_score (h : StripEntropy S M) (ha : Window A) (ht : Window T) :
    (∫ z in T, rootCost S A z) = ∫ ω, scoreSum (Repair.score S A) T ω ∂law := by
  rw [integral_scoreSum (Repair.measurable_score S ha) (Repair.score_bound h.site A) ht]
  exact integral_congr_ae (.of_forall (rootCost_eq_pressure h.submod h.site ha))

theorem average_gap (h : StripEntropy S M) (ha : Window A) (hb : Window B)
    (hc : Window C) (hw : Window T) (he : B ∩ C = A) (ht : T ⊆ B \ A) :
    (∫ z in T, rootCost S B z - rootCost S C z) ≤
      average S B - average S A - (average S (B ∪ C) - average S C) := by
  have hi (K : Set ℂ) (hk : Window K) : IntegrableOn (rootCost S K) T := by
    rw [funext (rootCost_eq_pressure h.submod h.site hk)]
    exact Repair.pressure_integrable h.site hk hw
  have hj (K : Set ℂ) (hk : Window K) := integrable_scoreSum
    (Repair.measurable_score S hk) (Repair.score_bound h.site K) hw
  have h₁ := integrable_sites S hb
  have h₂ := integrable_sites S ha
  have h₃ := integrable_sites S (hb.union hc)
  have h₄ := integrable_sites S hc
  have hx : Integrable (fun ω => S (sites ω B) - S (sites ω A)) law := h₁.sub h₂
  have hy : Integrable (fun ω => S (sites ω (B ∪ C)) - S (sites ω C)) law := h₃.sub h₄
  rw [integral_sub (hi _ hb) (hi _ hc), integral_score h hb hw, integral_score h hc hw,
    ← integral_sub (hj _ hb) (hj _ hc), average, average, average, average,
    ← integral_sub h₁ h₂, ← integral_sub h₃ h₄, ← integral_sub hx hy]
  refine integral_mono ((hj _ hb).sub (hj _ hc)) ((h₁.sub h₂).sub (h₃.sub h₄)) fun ω => ?_
  simp only [Repair.sum_eq h.translate hb, Repair.sum_eq h.translate hc,
    sites_union hb.bounded hc.bounded, ← Finset.sum_sub_distrib]
  apply increment_gap h.submod
  · rw [← sites_inter hb.bounded hc.bounded, he]
  · rw [← sites_sdiff hb.bounded ha.bounded]
    exact sites_mono (hb.sdiff ha).bounded ht ω

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
