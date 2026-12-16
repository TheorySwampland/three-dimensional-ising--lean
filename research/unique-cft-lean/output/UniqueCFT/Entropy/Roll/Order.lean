module

public import UniqueCFT.Entropy.Roll.Path
public import UniqueCFT.Entropy.SweepCompare

/-! Entropy increments on a subset of a circular layer. Tied arrivals
on this subset are included in the larger history at the same clock.
The resulting lower bound applies to an arbitrary bounded initial
window inside the old arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Real Set MeasureTheory Filter

variable {S : Finset Site → ℝ} {M d r s t δ ε : ℝ} {A E : Set ℂ}

theorem ordered (g : Gap d r) (hs : s ∈ Icc 0 (π/2)) (ht : t ∈ Icc 0 (π/2))
    (h : Submodular S) (hv : TranslationInvariant S) (ha : A ⊆ region d r 0 s)
    (he : E ⊆ layer d r s t) (ω : Circle × ℂ) :
    scoreSum (score S d r true) E ω ≤ S (sites ω A ∪ sites ω E) - S (sites ω A) := by
  have hf := sites_mono (layer_window d r s t).bounded he ω
  rw [scoreSum_eq hv]
  apply h.le_sweep _ _ (index d r ω) (prior d r true ω)
  · intro i hi
    apply Finset.Subset.trans _ (g.after hs ht (hf hi))
    apply Finset.union_subset_union (sites_mono (window _ _ _ _).bounded ha ω)
    intro j hj
    obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.erase_subset_erase _ hf hx, hy⟩
  · intro i _ hi
    exact ((mem_prior _ _ _ _ _ _).mp hi).1 rfl

theorem pressure_le (g : Gap d r) (hs : s ∈ Icc 0 (π/2)) (ht : t ∈ Icc 0 (π/2))
    (h : Submodular S) (hv : TranslationInvariant S) (hm : SiteBound S M)
    (hw : Window A) (hf : Window E) (ha : A ⊆ region d r 0 s) (he : E ⊆ layer d r s t) :
    (∫ z in E, pressure S d r z) ≤ average S (A ∪ E) - average S A := by
  have hi := integrable_sites S (hw.union hf)
  have hj := integrable_sites S hw
  have heq : (∫ ω, scoreSum (score S d r true) E ω ∂law) = ∫ z in E, pressure S d r z := by
    rw [integral_scoreSum (measurable_score S d r true) (score_bound hm d r true) hf]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hf.measurable] with z hz
    exact integral_congr_ae (g.score_eq ((g.layer_iff hs ht).mp (he hz)).1 S)
  unfold average
  rw [← integral_sub hi hj, ← heq]
  apply integral_mono
    (integrable_scoreSum (measurable_score S d r true) (score_bound hm d r true) hf) (hi.sub hj)
  intro ω
  rw [Pi.sub_apply, sites_union hw.bounded hf.bounded]
  exact ordered g hs ht h hv ha he ω

theorem disk_le (hu : Thin r ε δ) (h : Submodular S) (hv : TranslationInvariant S)
    (hm : SiteBound S M) (hw : Window A) (hf : Window E) {c : ℂ} (hc : ball c r ⊆ A)
    (hi : E ⊆ ball c (r + ε)) (ho : Disjoint E A) :
    average S (A ∪ E) - average S A ≤ volume.real E * rootMean S (r-δ) := by
  have he : (A ∪ E) \ A = E := by
    rw [union_sdiff_left]
    exact subset_antisymm sdiff_subset (fun _ hz => ⟨hz, Set.disjoint_left.mp ho hz⟩)
  conv_rhs => rw [← he]
  apply average_sweep_le h hv hm hw (hw.union hf) subset_union_left _
    (measurable_direction.comp (measurable_id'.sub_const c))
  intro ω
  refine ⟨fun _ => 0, fun i hi' j hj => Finset.mem_union.mpr (Or.inl ?_)⟩
  rw [he, mem_sites hf.bounded] at hi'
  rw [mem_sites hw.bounded]
  apply hc
  have hx := not_lt.mp (show ¬ dist (position ω i) c < r from
    fun hh => Set.disjoint_left.mp ho hi' (hc hh))
  have hy := mem_ball.mp (hi hi')
  rw [dist_eq_norm] at hx hy
  rw [mem_shiftedSites] at hj
  have hn : j - i ≠ 0 := fun he' => zero_notMem_tangentSites _ _ _ (he' ▸ hj)
  rw [mem_tangentSites] at hj
  have hd := hu.inside (w := rotation ω.1 (embed (j-i)))
    (by rw [LinearIsometryEquiv.norm_map]; exact one_le_norm_embed hn)
    ((sub_le_self _ hu.nonneg).trans hx) hy.le hj
  rw [← add_sub_assoc, ← position_add, sub_add_cancel] at hd
  rw [mem_ball, dist_eq_norm]
  exact hd.trans_le (sub_le_self _ hu.nonneg)

end UniqueCFT.Entropy.Sweep.Roll
end
