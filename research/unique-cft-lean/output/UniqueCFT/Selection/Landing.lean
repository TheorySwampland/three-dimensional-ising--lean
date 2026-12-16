module

public import UniqueCFT.Selection.Diameter

/-! Selection at infinity from local endpoint rigidity and absence of persistent
excursions away from the stable subset. Only the excursion estimate uses the
particular marking potential. -/

@[expose] public section
namespace UniqueCFT.Selection

open Set Filter Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X}

/-- If an observation at a late integer time is sufficiently close to G,
then the entire following unit interval lies in the prescribed tube. -/
theorem StableOn.unit_tube (hs : StableOn Y G) (hc : CompactTail Y) (hg : IsClosed G)
    (hne : G.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, infDist (Y n) G < d →
      ∀ t ∈ Icc (n : ℝ) (n + 1), infDist (Y t) G < r := by
  obtain ⟨d, _, hpos, hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  by_contra H
  have bad (j : ℕ) : ∃ (n : ℕ) (t : ℝ), j ≤ n ∧ infDist (Y n) G < d j ∧
      ((n : ℝ) ≤ t ∧ t ≤ (n : ℝ) + 1) ∧ r ≤ infDist (Y t) G := by
    by_contra! hn
    exact H ⟨d j, hpos j, eventually_atTop.mpr ⟨j, fun n hj hnear t ht =>
      hn n t hj hnear ht⟩⟩
  choose p s hp hd' hps hfar using bad
  have hp' := tendsto_atTop_mono hp tendsto_id
  obtain ⟨k, x, hk, hx⟩ := hc (fun j => (p j : ℝ)) (tendsto_natCast_atTop_atTop.comp hp')
  have hxG : x ∈ G := mem_of_tendsto_infDist hg hne hx
    (squeeze_zero' (Eventually.of_forall fun _ => infDist_nonneg)
      (Eventually.of_forall fun j => (hd' (k j)).le) (hd.comp hk.tendsto_atTop))
  have hlim := hs.forward_unit (p := p ∘ k) (s := s ∘ k) (hp'.comp hk.tendsto_atTop)
    (Eventually.of_forall fun j => hps (k j)) hxG hx
  have hle := ge_of_tendsto (((continuous_infDist_pt G).tendsto x).comp hlim)
    (Eventually.of_forall fun j => hfar (k j))
  rw [infDist_zero_of_mem hxG] at hle
  exact hr.not_ge hle

/-- A rigid tube induces a discrete endpoint identity for a possibly
smaller tube. Every sufficiently small marking threshold works. -/
theorem EndpointRigid.unmarked {r d : ℝ}
    (h : EndpointRigid Y G {x | infDist x G < r})
    (hunit : ∀ᶠ n : ℕ in atTop, infDist (Y n) G < d →
      ∀ t ∈ Icc (n : ℝ) (n + 1), infDist (Y t) G < r) :
    UnmarkedRigid Y G (fun n => d ≤ infDist (Y n) G) := by
  intro p q x y hx hy hp hseg hx' hy'
  refine h (fun j => p j) (fun j => q j) x y hx hy (tendsto_natCast_atTop_atTop.comp hp)
    ?_ hx' hy'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hunit
  filter_upwards [hseg, hp.eventually (eventually_ge_atTop N)] with j hj hnj
  refine ⟨Nat.cast_le.mpr hj.1, ?_⟩
  intro t ht
  have h0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht.1
  have hlo : p j ≤ ⌊t⌋₊ := Nat.le_floor ht.1
  have hhi : ⌊t⌋₊ ≤ q j := Nat.cast_le.mp ((Nat.floor_le h0).trans ht.2)
  exact hN _ (hnj.trans hlo) (lt_of_not_ge (hj.2 _ hlo hhi)) t
    ⟨Nat.floor_le h0, (Nat.lt_floor_add_one t).le⟩

/-- A rigid tube containing the entire tail forces any two cluster points
in G to agree. Observation times need no initial ordering. -/
theorem EndpointRigid.subsingleton_of_eventually {U : Set X}
    (h : EndpointRigid Y G U) (hseg : ∀ᶠ t in atTop, Y t ∈ U)
    (hsub : clusterSet Y ⊆ G) : (clusterSet Y).Subsingleton := by
  intro x hx y hy
  obtain ⟨a, ha, hx'⟩ := hx
  obtain ⟨b, hb, hy'⟩ := hy
  have hidx (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ a j ≤ b n :=
    ((eventually_ge_atTop j).and (hb.eventually (eventually_ge_atTop (a j)))).exists
  choose k hk hk' using hidx
  have htk := tendsto_atTop_mono hk tendsto_id
  refine h a (b ∘ k) x y (hsub ⟨a, ha, hx'⟩) (hsub ⟨b, hb, hy'⟩) ha ?_
    hx' (hy'.comp htk)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hseg
  exact (ha.eventually (eventually_ge_atTop T)).mono fun j hj =>
    ⟨hk' j, fun _ ht => hT _ (hj.trans ht.1)⟩

/-- If the stable set contains every cluster point, the limiting state is unique. -/
theorem LocalRigidity.cluster_subsingleton (h : LocalRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsCompact G) (hne : G.Nonempty) (hsub : clusterSet Y ⊆ G) :
    (clusterSet Y).Subsingleton := by
  obtain ⟨r, hr, hrig⟩ := h.tube hc hs hg hne
  have hd := hc.tendsto_of_constant_on_cluster (continuous_infDist_pt G)
    (fun _ hx => infDist_zero_of_mem (hsub hx))
  exact hrig.subsingleton_of_eventually (hd.eventually (gt_mem_nhds hr)) hsub

/-- An observation outside G at arbitrarily large real times yields a
threshold with arbitrarily late marked integers and rigid unmarked intervals. -/
theorem LocalRigidity.recurrent_of_not_subset (h : LocalRigidity Y G)
    (hc : CompactTail Y) (hs : StableOn Y G) (hg : IsCompact G) (hne : G.Nonempty)
    (hbad : ¬ clusterSet Y ⊆ G) :
    ∃ d > 0, UnmarkedRigid Y G (fun n => d ≤ infDist (Y n) G) ∧
      ∃ᶠ n : ℕ in atTop, d ≤ infDist (Y n) G := by
  obtain ⟨x, hx, hxG⟩ := Set.not_subset.mp hbad
  have hxpos := (hg.isClosed.notMem_iff_infDist_pos hne).mp hxG
  obtain ⟨R, hR, hrig⟩ := h.tube hc hs hg hne
  let r := min R (infDist x G / 2)
  have hr : 0 < r := lt_min hR (half_pos hxpos)
  have hrig' : EndpointRigid Y G {y | infDist y G < r} := by
    apply hrig.mono
    intro y hy
    change infDist y G < r at hy
    exact hy.trans_le (min_le_left R _)
  obtain ⟨d, hd, hunit⟩ := hs.unit_tube hc hg.isClosed hne hr
  refine ⟨d, hd, hrig'.unmarked hunit, ?_⟩
  have hrx : r < infDist x G := (min_le_right _ _).trans_lt (half_lt_self hxpos)
  have hv : ∃ᶠ t in atTop, r < infDist (Y t) G :=
    frequently_of_mem_clusterSet hx (p := fun y => r < infDist y G)
      (((continuous_infDist_pt G).tendsto x).eventually (lt_mem_nhds hrx))
  apply (tendsto_nat_floor_atTop (α := ℝ)).frequently
  apply (hv.and_eventually ((eventually_ge_atTop (0 : ℝ)).and
    (tendsto_nat_floor_atTop.eventually hunit))).mono
  intro t ht
  exact le_of_not_gt fun ht' => ht.1.not_ge (ht.2.2 ht' t
    ⟨Nat.floor_le ht.2.1, (Nat.lt_floor_add_one t).le⟩).le

/-- The selection criterion. For a small threshold, late unmarked intervals
lie in a single chart. Excluding recurrent marked visits gives a full
real-time limit in G. -/
theorem LocalRigidity.tendsto_of_no_visits (h : LocalRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty) (hsub : G ⊆ clusterSet Y)
    (hvis : ∀ d : ℝ, 0 < d → UnmarkedRigid Y G (fun n => d ≤ infDist (Y n) G) →
      ∀ᶠ n : ℕ in atTop, ¬ d ≤ infDist (Y n) G) :
    ∃ x ∈ G, Tendsto Y atTop (𝓝 x) := by
  have hg' := hc.cluster_compact.of_isClosed_subset hg hsub
  have hKG : clusterSet Y ⊆ G := by
    by_contra hbad
    obtain ⟨d, hd, hr, hv⟩ := h.recurrent_of_not_subset hc hs hg' hne hbad
    exact hv (hvis d hd hr)
  have hsingle := h.cluster_subsingleton hc hs hg' hne hKG
  obtain ⟨x, hx⟩ := hc.cluster_nonempty
  exact ⟨x, hKG hx, hc.tendsto_of_unique fun _ hy => hsingle hy hx⟩

end UniqueCFT.Selection
