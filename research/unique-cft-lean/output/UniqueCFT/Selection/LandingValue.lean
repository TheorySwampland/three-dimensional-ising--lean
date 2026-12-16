module

public import UniqueCFT.Selection.LandingInterval
public import UniqueCFT.Selection.Connected
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Selection without local endpoint rigidity. If the potential has a
thin set of values on equality states, every cluster point is an equality
state. Connectedness then gives uniqueness once separating observables
have the same property. No continuity of the potential value is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X}
  {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ} {c : X → ℝ}

/-- Stability on every cluster point implies stability for vanishing shifts. -/
theorem StableOn.stableTail (hs : StableOn Y G) (hsub : clusterSet Y ⊆ G) : StableTail Y := by
  intro t s x ht hx hsmall
  refine hs t s x (hsub ⟨t, ht, hx⟩) ht hx ⟨1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hsmall 1 zero_lt_one] with j hj
  simpa only [Real.dist_eq, sub_zero] using hj.le

/-- A cluster point outside a closed stable set forces visits outside a
fixed tube at arbitrarily late integer times. -/
theorem StableOn.recurrent_of_not_subset (hs : StableOn Y G) (hc : CompactTail Y)
    (hg : IsClosed G) (hne : G.Nonempty) (hbad : ¬ clusterSet Y ⊆ G) :
    ∃ d > 0, ∃ᶠ n : ℕ in atTop, d ≤ infDist (Y n) G := by
  obtain ⟨x, hx, hxG⟩ := Set.not_subset.mp hbad
  have hpos := (hg.notMem_iff_infDist_pos hne).mp hxG
  obtain ⟨d, hd, hunit⟩ := hs.unit_tube hc hg hne (half_pos hpos)
  have hv := frequently_of_mem_clusterSet hx (p := fun y => infDist x G / 2 < infDist y G)
    (((continuous_infDist_pt G).tendsto x).eventually (lt_mem_nhds (half_lt_self hpos)))
  refine ⟨d, hd, (tendsto_nat_floor_atTop (α := ℝ)).frequently ?_⟩
  apply (hv.and_eventually ((eventually_ge_atTop (0 : ℝ)).and
    (tendsto_nat_floor_atTop.eventually hunit))).mono
  intro t ht
  exact le_of_not_gt fun ht' => ht.1.not_ge (ht.2.2 ht' t
    ⟨Nat.floor_le ht.2.1, (Nat.lt_floor_add_one t).le⟩).le

/-- A cluster point outside the equality set forces recurrent gains of
uniform size. The starting thresholds need not tend to infinity. -/
theorem PotentialControl.recurrent_gains (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T))
    (hbad : ¬ clusterSet Y ⊆ equalitySet Y M T) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∃ᶠ n : ℕ in atTop, sample (M k) n + δ ≤ sample (M k) (n + 1) := by
  obtain ⟨r, hr, hvis⟩ := hs.recurrent_of_not_subset hc isClosed_equalitySet
    (h.equalitySet_nonempty hc hb) hbad
  let S := fun k => max (T k) k
  have hTS : ∀ k, T k ≤ S k := fun _ => le_max_left _ _
  have hS : Tendsto S atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id
  have hsub : equalitySet Y M S ⊆ equalitySet Y M T := by
    rintro x ⟨k, t, hk, ht, hlate, hd, hx⟩
    exact ⟨k, t, hk, ht, hlate.mono fun j hj => (Nat.cast_le.mpr (hTS (k j))).trans hj, hd, hx⟩
  obtain ⟨δ, hδ, hg⟩ := (h.raise hTS).exists_gain hS hc hs hsub hr
  have hgain : ∀ᶠ k in atTop, ∃ᶠ n : ℕ in atTop, sample (M k) n + δ ≤ sample (M k) (n + 1) := by
    filter_upwards [hg, h.slope] with k hg' hsl
    apply (hvis.and_eventually (eventually_ge_atTop (S k))).mono
    intro n hn
    have hn' : (T k : ℝ) ≤ n := Nat.cast_le.mpr ((hTS k).trans hn.2)
    have hlow := hsl.growth hn' (le_add_of_nonneg_right zero_le_one) (hg' n hn.2 hn.1)
    rw [add_sub_cancel_left, mul_one] at hlow
    simpa only [sample, Nat.cast_add, Nat.cast_one] using le_sub_iff_add_le'.mp hlow
  exact ⟨δ, hδ, hgain⟩

/-- A genuine excursion gives a whole interval of values. -/
theorem PotentialControl.interval_of_not_subset (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T)) (hv : RelativeValue Y M T L c)
    (hbad : ¬ clusterSet Y ⊆ equalitySet Y M T) :
    ∃ x ∈ equalitySet Y M T, ∃ d > 0, Icc (c x - d) (c x) ⊆ c '' equalitySet Y M T := by
  obtain ⟨δ, hδ, hgain⟩ := h.recurrent_gains hc hb hs hbad
  obtain ⟨x, hx, him⟩ := h.interval_of_gains hc recognizes_equality_set hv hb hδ hgain
  exact ⟨x, hx, δ / 2, half_pos hδ, him⟩

/-- If the equality values have empty interior, the cluster set equals
the equality set. The value may be discontinuous and need only recover
differences on pairs of quiet observations. -/
theorem PotentialControl.cluster_eq_of_empty_interior (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T)) (hv : RelativeValue Y M T L c)
    (he : interior (c '' equalitySet Y M T) = ∅) :
    clusterSet Y = equalitySet Y M T := by
  refine Subset.antisymm ?_ equalitySet_subset_clusterSet
  by_contra hbad
  obtain ⟨x, _, d, hd, hi⟩ := h.interval_of_not_subset hc hb hs hv hbad
  obtain ⟨r, hr, hr'⟩ := exists_between (sub_lt_self (c x) hd)
  have hmem : r ∈ interior (c '' equalitySet Y M T) :=
    interior_maximal (Ioo_subset_Icc_self.trans hi) isOpen_Ioo ⟨hr, hr'⟩
  exact Set.notMem_empty r (he ▸ hmem)

/-- It suffices to separate the equality states by continuous observations
whose ranges there contain no interval. -/
theorem PotentialControl.tendsto_of_separating_values (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T)) (hv : RelativeValue Y M T L c)
    (he : interior (c '' equalitySet Y M T) = ∅)
    (hsep : ∀ x ∈ equalitySet Y M T, ∀ y ∈ equalitySet Y M T, x ≠ y →
      ∃ f : X → ℝ, ContinuousOn f (equalitySet Y M T) ∧
        interior (f '' equalitySet Y M T) = ∅ ∧ f x ≠ f y) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) := by
  have heq := h.cluster_eq_of_empty_interior hc hb hs hv he
  have hu := hc.cluster_subsingleton_of_readings (hs.stableTail heq.subset) (by rwa [heq])
  obtain ⟨x, hx⟩ := hc.cluster_nonempty
  exact ⟨x, heq.subset hx, hc.tendsto_of_unique fun _ hy => hu hy hx⟩

/-- Countably many equality states suffice. Neither a uniform separation
of these states nor an ambient stability assumption is needed. -/
theorem PotentialControl.tendsto_of_countable (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T)) (hv : RelativeValue Y M T L c)
    (hcount : (equalitySet Y M T).Countable) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) := by
  have he := interior_eq_empty_iff_dense_compl.mpr ((hcount.image c).dense_compl ℝ)
  have heq := h.cluster_eq_of_empty_interior hc hb hs hv he
  have hu := hc.cluster_subsingleton_of_countable (hs.stableTail heq.subset)
    (hcount.mono heq.subset)
  obtain ⟨x, hx⟩ := hc.cluster_nonempty
  exact ⟨x, heq.subset hx, hc.tendsto_of_unique fun _ hy => hu hy hx⟩

end UniqueCFT.Selection
end
