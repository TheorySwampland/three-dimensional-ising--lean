module

public import UniqueCFT.Entropy.Loop.Order

/-! Exact entropy increment on the plane from the entry-clock score.
The comparison of tied and untied sums is made before changing to
polar coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real MeasureTheory Filter

variable {a b d r M : ℝ} {S : Finset Site → ℝ}

/-- Both finite order bounds apply to the same displacement sample. -/
theorem Gap.sums (h : Gap d r) (hs : Submodular S) (ht : TranslationInvariant S)
    (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2)) (hab : a ≤ b)
    (ω : Circle × ℂ) :
    scoreSum (score S d r true) (layer d r a b) ω ≤
        S (sites ω (region d r 0 b)) - S (sites ω (region d r 0 a)) ∧
      S (sites ω (region d r 0 b)) - S (sites ω (region d r 0 a)) ≤
        scoreSum (score S d r false) (layer d r a b) ω := by
  have hi : Disjoint (sites ω (layer d r a b)) (sites ω (region d r 0 a)) := by
    rw [layer, sites_sdiff (window _ _ _ _).bounded (window _ _ _ _).bounded]
    exact Finset.sdiff_disjoint
  have he : sites ω (region d r 0 a) ∪ sites ω (layer d r a b) = sites ω (region d r 0 b) := by
    rw [layer, sites_sdiff (window _ _ _ _).bounded (window _ _ _ _).bounded,
      Finset.union_sdiff_of_subset (sites_mono (window _ _ _ _).bounded (mono le_rfl hab) ω)]
  rw [scoreSum_eq ht, scoreSum_eq ht, ← he]
  exact ⟨hs.le_sweep _ _ (index d r ω) (prior d r true ω) (fun _ => h.after ha hb)
      (fun _ _ hh => ((mem_prior _ _ _ _ _ _).mp hh).1 rfl),
    hs.sweep_le hi (index d r ω) (prior d r false ω) (fun _ => h.before ha hb)⟩

/-- Integrating the two sums gives a single plane integral. The common
boundary for the rooted score is the physical disk at the entry angle. -/
theorem Gap.increment (h : Gap d r) (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2)) (hab : a ≤ b) :
    entropy S d r b - entropy S d r a = ∫ z in layer d r a b, pressure S d r z := by
  have hw := layer_window d r a b
  have hp := integrable_sites S (window d r 0 b)
  have hq := integrable_sites S (window d r 0 a)
  have hi (c : Bool) := integrable_scoreSum (measurable_score S d r c)
    (score_bound hm d r c) hw
  have he (c : Bool) : (∫ ω, scoreSum (score S d r c) (layer d r a b) ω ∂law) =
      ∫ z in layer d r a b, pressure S d r z := by
    rw [integral_scoreSum (measurable_score S d r c) (score_bound hm d r c) hw]
    cases c
    · rfl
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hw.measurable] with z hz
    exact integral_congr_ae (h.score_eq ((h.layer_iff ha hb).mp hz).1 S)
  unfold entropy Sweep.average
  rw [← integral_sub hp hq]
  exact le_antisymm
    ((integral_mono (hp.sub hq) (hi false) (fun ω => (h.sums hs ht ha hb hab ω).2)).trans_eq
      (he false))
    ((he true).symm.trans_le
      (integral_mono (hi true) (hp.sub hq) (fun ω => (h.sums hs ht ha hb hab ω).1)))

end UniqueCFT.Entropy.Sweep.ArcLoop
end
