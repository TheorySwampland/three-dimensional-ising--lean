module

public import UniqueCFT.Selection.DescentSet

/-! Selection with relative local rigidity on arbitrary subsets of
the equality states. A global fall would produce a nonempty subset
on which even one such neighborhood is impossible. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X} {x : X}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

theorem PassageGain.small_tail (h : PassageGain Y M T)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k))) (hd : ¬ RepeatedDrop Y M T univ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, a ≤ b → dist (Y a) (Y b) < ε := by
  by_contra hbad
  have hh : ∃ᶠ a : ℕ in atTop, ∃ b : ℕ, a ≤ b ∧ ε ≤ dist (Y a) (Y b) := by
    by_contra h'
    exact hbad ((not_frequently.mp h').mono fun _ ha b hab =>
      lt_of_not_ge fun hb => ha ⟨b,hab,hb⟩)
  obtain ⟨δ,hδ,hg⟩ := h ε he
  have hv : ∀ᶠ k in atTop, ∃ᶠ n : ℕ in atTop,
      sample (M k) n + δ ≤ sample (M k) (n+1) := by
    filter_upwards [hg] with k hk
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨a,ha,b,hab,he⟩ := frequently_atTop.mp hh (max (T k) N)
    obtain ⟨n,hn,_,hg'⟩ := hk a b ((le_max_left _ _).trans ha) hab he
    exact ⟨n,((le_max_right _ _).trans ha).trans hn,hg'⟩
  obtain ⟨a,b,_,hf⟩ := late_drop_of_gains T hb hδ hv
  exact hd ⟨δ/2,half_pos hδ,hf.frequently.mono fun k hk =>
    ⟨a k,b k,hk.1,hk.2.1,hk.2.2,fun _ _ => mem_univ _⟩⟩

theorem PassageGain.converge (h : PassageGain Y M T)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k))) (hd : ¬ RepeatedDrop Y M T univ)
    (hs : StableOn Y G) (hx : x ∈ G) (hy : x ∈ clusterSet Y) :
    Tendsto Y atTop (𝓝 x) := by
  obtain ⟨t,ht,hx'⟩ := hy
  let p := fun j => ⌊t j⌋₊
  have hp : Tendsto p atTop atTop := tendsto_nat_floor_atTop.comp ht
  have hl : Tendsto (fun j => Y (p j)) atTop (𝓝 x) := by
    refine hs.back_unit hp ?_ hx hx'
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with j hj
    exact ⟨Nat.floor_le hj,(Nat.lt_floor_add_one _).le⟩
  have hi : Tendsto (fun n : ℕ => Y n) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h.small_tail hb hd (half_pos he)] with n hn
    obtain ⟨j,hj,hj'⟩ := ((hp.eventually (eventually_ge_atTop n)).and
      (Metric.tendsto_nhds.mp hl (ε/2) (half_pos he))).exists
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hn _ hj) hj').trans_eq (add_halves ε))
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨d,hδ,hunit⟩ := hs.discrete_ball hx hU
  filter_upwards [eventually_ge_atTop 0,tendsto_nat_floor_atTop.eventually
    (hunit.and (Metric.tendsto_nhds.mp hi d hδ))] with u hu hu'
  exact hu'.1 hu'.2 u ⟨Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩

theorem PotentialControl.tendsto_hereditary (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T))
    (hl : HereditaryRigidity Y (equalitySet Y M T))
    (hv : EndpointDifference Y M T L) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) := by
  let S := fun k => max (T k) k
  have hTS : ∀ k, T k ≤ S k := fun _ => le_max_left _ _
  have hS : Tendsto S atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id
  have hsub : equalitySet Y M S ⊆ equalitySet Y M T := by
    rintro x ⟨k,t,hk,ht,hlate,hd,hx⟩
    exact ⟨k,t,hk,ht,hlate.mono fun _ hj => (Nat.cast_le.mpr (hTS _)).trans hj,hd,hx⟩
  have hv' : EndpointDifference Y M S L :=
    fun k t u x hk ht hu hx hy => hv k t u x hk (ht.lower hTS) (hu.lower hTS) hx hy
  have hr : RecognizesEndpoints Y (equalitySet Y M T) M S L :=
    fun k t x hk ht hx => hsub (recognizes_equality_set k t x hk ht hx)
  have hne := h.equalitySet_nonempty hc hb
  have hg := (h.raise hTS).passage hS hc hs isClosed_equalitySet hne hsub hl
  obtain ⟨x,hx⟩ := hne
  refine ⟨x,hx,hg.converge hb ?_ hs hx (equalitySet_subset_clusterSet hx)⟩
  exact fun h' => h'.incompatible (h.raise hTS) hS hc hs hr hv' hg hl

end UniqueCFT.Selection
