module

public import UniqueCFT.Entropy.SweepScore
public import UniqueCFT.Entropy.SweepShell
public import UniqueCFT.Entropy.SweepOrder
import Mathlib.Tactic.Linarith

/-! Comparison inequalities for a growing window. The first is valid for
any entry clock whose past contains the tangent disk. The last gives a
two-sided bound for arbitrary increments in a thin shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric
variable {S : Finset Site → ℝ} {b r t δ : ℝ} {A B : Set ℂ} {n : ℂ → Circle}

/-- A moving-disk upper bound. Entry times may tie and need not be
measurable because the clock is only used inside individual samples. -/
theorem average_sweep_le (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (ha : Window A) (hc : Window B) (hac : A ⊆ B) (r : ℝ) (hn : Measurable n)
    (hp : ∀ ω, ∃ clock : Site → ℝ, ∀ i ∈ sites ω (B \ A),
      shiftedSites r n ω i ⊆ sites ω A ∪ earlier clock (sites ω (B \ A)) i) :
    average S B - average S A ≤ volume.real (B \ A) * rootMean S r := by
  unfold average
  have hi := integrable_sites S hc
  have hj := integrable_sites S ha
  rw [← integral_sub hi hj, ← integral_rootSum hb r hn (hc.sdiff ha)]
  apply integral_mono (hi.sub hj) (integrable_rootSum hb r hn (hc.sdiff ha))
  intro ω
  obtain ⟨clock,hp⟩ := hp ω
  have hd : Disjoint (sites ω (B \ A)) (sites ω A) := by
    rw [sites_sdiff hc.bounded ha.bounded]
    exact Finset.sdiff_disjoint
  have he := h.sweep_le hd clock (shiftedSites r n ω) hp
  rw [show sites ω A ∪ sites ω (B \ A) = sites ω B by
    rw [sites_sdiff hc.bounded ha.bounded, Finset.union_sdiff_of_subset (sites_mono hc.bounded hac ω)],
    ← rootSum_eq hs] at he
  exact he

/-- A lower bound when the tangent disk covers all possible predecessors.
It is enough to contain every other site of the final region. -/
theorem root_le_average (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (ha : Window A) (hc : Window B) (hac : A ⊆ B) (r : ℝ) (hn : Measurable n)
    (hp : ∀ ω, ∀ i ∈ sites ω (B \ A), ∀ j ∈ sites ω B, j ≠ i → j ∈ shiftedSites r n ω i) :
    volume.real (B \ A) * rootMean S r ≤ average S B - average S A := by
  unfold average
  have hi := integrable_sites S hc
  have hj := integrable_sites S ha
  rw [← integral_sub hi hj, ← integral_rootSum hb r hn (hc.sdiff ha)]
  apply integral_mono (integrable_rootSum hb r hn (hc.sdiff ha)) (hi.sub hj)
  intro ω
  have he := h.le_sweep (sites ω (B \ A)) (sites ω A) (fun _ => (0 : ℝ))
    (shiftedSites r n ω) (by
      intro i h₁ j hj'
      apply hp ω i h₁ j
      · rcases Finset.mem_union.mp hj' with h₂ | h₂
        · exact sites_mono hc.bounded hac ω h₂
        · exact sites_mono hc.bounded sdiff_subset ω
            (Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).2
      · rcases Finset.mem_union.mp hj' with h₂ | h₂
        · rw [sites_sdiff hc.bounded ha.bounded] at h₁
          exact fun e => (Finset.mem_sdiff.mp h₁).2 (e ▸ h₂)
        · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).1)
    (fun i _ => notMem_shiftedSites _ _ _ i)
  rw [show sites ω A ∪ sites ω (B \ A) = sites ω B by
    rw [sites_sdiff hc.bounded ha.bounded, Finset.union_sdiff_of_subset (sites_mono hc.bounded hac ω)],
    ← rootSum_eq hs] at he
  exact he

private theorem root_radius (ha : Window A) (hc : Window B)
    (hlo : ball 0 (r-t) ⊆ A) (hhi : B ⊆ ball 0 (r+t))
    {ω : Circle × ℂ} {i : Site} (hi : i ∈ sites ω (B \ A)) :
    r - t ≤ ‖position ω i‖ ∧ ‖position ω i‖ ≤ r + t := by
  obtain ⟨h₁,h₂⟩ := (mem_sites (hc.sdiff ha).bounded).mp hi
  have hl := mt (@hlo (position ω i)) h₂
  have hu := hhi h₁
  rw [mem_ball, dist_zero_right, not_lt] at hl
  rw [mem_ball, dist_zero_right] at hu
  exact ⟨hl,hu.le⟩

/-- Two-sided comparison with the same radial score for every new site.
The region between the two fixed disks may have an arbitrary shape. -/
theorem Thin.average_bounds (ht : Thin r t δ)
    (h : Submodular S) (hs : TranslationInvariant S) (hb : SiteBound S b)
    (ha : Window A) (hc : Window B) (hac : A ⊆ B)
    (hlo : ball 0 (r-t) ⊆ A) (hhi : B ⊆ ball 0 (r+t)) :
    volume.real (B \ A) * rootMean S (r + δ) ≤ average S B - average S A ∧
    average S B - average S A ≤ volume.real (B \ A) * rootMean S (r - δ) := by
  constructor
  · apply root_le_average h hs hb ha hc hac _ measurable_direction
    intro ω i hi j hj hji
    obtain ⟨hx,hx'⟩ := root_radius ha hc hlo hhi hi
    rw [mem_shiftedSites, mem_tangentSites]
    refine ht.outside ?_ hx hx' ?_
    · rw [LinearIsometryEquiv.norm_map]
      exact one_le_norm_embed (sub_ne_zero.mpr hji)
    · have hu := hhi ((mem_sites hc.bounded).mp hj)
      rwa [← position_add, sub_add_cancel, ← dist_zero_right, ← mem_ball]
  · apply average_sweep_le h hs hb ha hc hac _ measurable_direction
    intro ω
    refine ⟨fun _ => 0, ?_⟩
    intro i hi j hj
    obtain ⟨hx,hx'⟩ := root_radius ha hc hlo hhi hi
    apply Finset.mem_union.mpr
    left
    rw [mem_sites ha.bounded]
    apply hlo
    rw [mem_ball, dist_zero_right]
    rw [mem_shiftedSites] at hj
    have hn : j - i ≠ 0 := fun he => zero_notMem_tangentSites _ _ _ (he ▸ hj)
    rw [mem_tangentSites] at hj
    have hw := one_le_norm_embed hn
    have hd := ht.inside (w := rotation ω.1 (embed (j-i)))
      (by rw [LinearIsometryEquiv.norm_map]; exact hw) hx hx' hj
    rwa [← position_add, sub_add_cancel] at hd

end UniqueCFT.Entropy.Sweep
end
