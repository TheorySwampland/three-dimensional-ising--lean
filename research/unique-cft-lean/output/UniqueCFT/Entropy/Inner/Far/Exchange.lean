module

public import UniqueCFT.Entropy.Inner.Far.Sparse
public import UniqueCFT.Entropy.Inner.Far.Motion
public import UniqueCFT.Entropy.SweepExterior
import Mathlib.Tactic.Linarith

/-! The mean two-sided chain controls a sparse family of roots.
The given history and its complement are tested in the original
orientation-averaged lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Polygon

variable {H : ℂ → Set ℂ} {S : Finset Site → ℝ} {M : ℝ} {T U B D : Set ℂ}

theorem Moving.weak_mean (hH : Moving H) (h : StripEntropy S M) (he : ExteriorDecay S)
    (hB : Window B) (hD : Window D) (hU : Window U) (hT : Window T)
    (h₁ : Disjoint B D) (h₂ : Disjoint U D) (h₃ : Disjoint U B)
    (clock : ℂ → ℝ)
    (hi : ∀ᵐ ω ∂law, InjOn (fun i => clock (position ω i)) (sites ω T))
    (hu : T ⊆ U) (hx : ∀ z ∈ T, H z ⊆ U) (hn : ∀ z ∈ T, z ∉ H z)
    (hh : ∀ z ∈ T, ∀ w ∈ T, clock z < clock w → z ∈ H w ∧ H z ⊆ H w) :
    (∫ z in T, rootCost S (B ∪ H z) z + rootCost S (D ∪ (U \ H z)) z) ≤
      average S (U ∪ B) + average S (U ∪ D) - average S B - average S D := by
  have ha := (Moving.const hB).union hH
  have hb := (Moving.const hD).union ((Moving.const hU).diff hH)
  obtain ⟨ia,ia',ea⟩ := ha.integral h hT true
  obtain ⟨ib,ib',eb⟩ := hb.integral h hT true
  have hp := integrable_sites S (hB.union hU)
  have hr := integrable_sites S (hD.union hU)
  have hm := integrable_sites S hB
  have hl := integrable_sites S hD
  have hk := integral_mono_ae (ia.add ib) (((hp.add hr).sub hm).sub hl)
  simp only [Pi.add_def,Pi.sub_def] at hk
  have hs := hk (by
    filter_upwards [hi] with ω hω
    let A (i : Site) := sites ω (H (position ω i))
    have hw (i : Site) (hit : i ∈ sites ω T) := (mem_sites hT.bounded).mp hit
    have hw₁ (i) (hit : i ∈ sites ω T) : insert i (A i) ⊆ sites ω U :=
      Finset.insert_subset ((mem_sites hU.bounded).mpr (hu (hw i hit)))
        (sites_mono hU.bounded (hx _ (hw i hit)) ω)
    have hw₂ (i) (hit : i ∈ sites ω T) : i ∉ A i :=
      mt (mem_sites (hH.window _).bounded).mp (hn _ (hw i hit))
    have hw₃ (i) (hit : i ∈ sites ω T) (j) (hjt : j ∈ sites ω T)
        (hc : clock (position ω i) < clock (position ω j)) : insert i (A i) ⊆ A j := by
      obtain ⟨hij,hm'⟩ := hh _ (hw i hit) _ (hw j hjt) hc
      exact Finset.insert_subset ((mem_sites (hH.window _).bounded).mpr hij)
        (sites_mono (hH.window _).bounded hm' ω)
    have ht := sparse_exchange h.submod he (sites_disjoint hB hD h₁ ω)
      (sites_disjoint hU hD h₂ ω) (sites_disjoint hU hB h₃ ω) hω hw₁ hw₂ hw₃
    simp only [← Finset.sum_add_distrib,sampled,ite_true,
      sites_union hB.bounded hU.bounded,sites_union hD.bounded hU.bounded,
      sites_union hB.bounded (hH.window _).bounded,
      sites_union hD.bounded (hU.bounded.subset sdiff_subset),
      sites_sdiff hU.bounded (hH.window _).bounded]
    exact ht)
  have hj : Integrable (fun ω => S (sites ω (B ∪ U)) + S (sites ω (D ∪ U))) law := hp.add hr
  rw [integral_add ia ib, ea, eb, ← integral_add ia' ib',
    integral_sub (hj.sub' hm) hl,integral_sub hj hm,integral_add hp hr] at hs
  simp only [price_true] at hs
  rw [union_comm U B,union_comm U D]
  exact hs

end UniqueCFT.Entropy.Sweep.Inner.Far
end
