module

public import UniqueCFT.Selection.LandingValue
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Choose

/-! Countable selection using only comparisons at the same state.
A fixed ultrafilter synchronizes a continuum of observation sequences.
Comparison itself uses ordinary subsequences of just two observations.
There is no need to assign an absolute potential value to any state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X}
  {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

/-- Every late sequence converges along any fixed ultrafilter above
the tail. Projecting to the compact cluster set avoids any completeness
or properness requirement on the surrounding metric space. -/
theorem CompactTail.ultrafilter_limit (hc : CompactTail Y) {F : Ultrafilter ℕ}
    (hF : (F : Filter ℕ) ≤ atTop) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ x ∈ clusterSet Y, Tendsto (Y ∘ t) F (𝓝 x) := by
  choose z hz hnear using fun j => hc.cluster_compact.exists_infDist_eq_dist
    hc.cluster_nonempty (Y (t j))
  have hmem : (F.map z : Filter X) ≤ 𝓟 (clusterSet Y) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Eventually.of_forall hz
  obtain ⟨x, hx, hx'⟩ := hc.cluster_compact.ultrafilter_le_nhds _ hmem
  rw [Ultrafilter.coe_map] at hx'
  have hxz : Tendsto z F (𝓝 x) := hx'
  refine ⟨x, hx, hxz.congr_dist ?_⟩
  exact ((hc.tendsto_infDist.comp ht).mono_left hF).congr
    (fun j => (hnear j).trans (dist_comm _ _))

/-- A fall of fixed size forces as many equality states as there are
real depths in the interval. Equality of two states on the same
subsequence would imply equality of the depths. -/
theorem PotentialControl.inject_depths (h : PotentialControl M T L e) (hc : CompactTail Y)
    (hr : RecognizesEndpoints Y G M T L) (hv : EndpointDifference Y M T L)
    {a b : ℕ → ℕ} {d : ℝ} (hd : 0 < d) (ha : Tendsto a atTop atTop)
    (hdrop : ∀ᶠ k in atTop, T k ≤ a k ∧ a k ≤ b k ∧ d ≤ M k (a k) - M k (b k)) :
    ∃ f : Icc 0 d → G, Function.Injective f := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose t ht hlim using fun s : Icc 0 d => h.at_depth hd ha hdrop s.property
  choose x _ hx using fun s => hc.ultrafilter_limit hF (ht s).time
  have hxG (s : Icc 0 d) : x s ∈ G := by
    obtain ⟨k, hk, hseq⟩ := ((hx s).mapClusterPt.mono hF).tendsto_subseq
    exact hr k (t s ∘ k) _ hk ((ht s).comp hk.tendsto_atTop) hseq
  refine ⟨fun s => ⟨x s, hxG s⟩, ?_⟩
  intro r s heq
  have hxy : x r = x s := congrArg Subtype.val heq
  obtain ⟨k, hk, hseq⟩ := (((hx r).prodMk_nhds (hx s)).mapClusterPt.mono hF).tendsto_subseq
  have hleft : Tendsto (Y ∘ t r ∘ k) atTop (𝓝 (x r)) := hseq.fst_nhds
  have hright : Tendsto (Y ∘ t s ∘ k) atTop (𝓝 (x r)) := by
    rw [hxy]
    exact hseq.snd_nhds
  have hkt := hk.tendsto_atTop
  have hzero := hv k (t r ∘ k) (t s ∘ k) (x r) hk ((ht r).comp hkt) ((ht s).comp hkt)
    hleft hright
  have hdiff : Tendsto (fun j => M (k j) (t r (k j)) - M (k j) (t s (k j)))
      atTop (𝓝 (s.val - r.val)) := by
    simpa only [Function.comp_def, sub_sub_sub_cancel_left] using
      ((hlim s).sub (hlim r)).comp hkt
  exact Subtype.ext (sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)).symm

/-- Countably many equality states exclude an interval of distinct depths.
Only the comparison at the same limiting state is used. -/
theorem PotentialControl.cluster_eq_of_countable (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T)) (hv : EndpointDifference Y M T L)
    (hcount : (equalitySet Y M T).Countable) :
    clusterSet Y = equalitySet Y M T := by
  refine Subset.antisymm ?_ equalitySet_subset_clusterSet
  by_contra hbad
  obtain ⟨δ, hδ, hg⟩ := h.recurrent_gains hc hb hs hbad
  obtain ⟨_, _, ha, hfall⟩ := late_drop_of_gains T hb hδ hg
  obtain ⟨_, hinj⟩ := h.inject_depths hc recognizes_equality_set hv (half_pos hδ) ha hfall
  have := hcount.to_subtype
  have hc' : (Icc (0 : ℝ) (δ / 2)).Countable := countable_coe_iff.mp hinj.countable
  have hempty := interior_eq_empty_iff_dense_compl.mpr (hc'.dense_compl ℝ)
  rw [interior_Icc] at hempty
  obtain ⟨r, hr, hr'⟩ := exists_between (half_pos hδ)
  exact Set.notMem_empty r (hempty ▸ (show r ∈ Ioo 0 (δ / 2) from ⟨hr, hr'⟩))

/-- An alternative to local chart rigidity when the equality set is countable.
The differences can be obtained by comparing loops at a common state. -/
theorem PotentialControl.tendsto_of_countable_difference (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T)) (hv : EndpointDifference Y M T L)
    (hcount : (equalitySet Y M T).Countable) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) := by
  have heq := h.cluster_eq_of_countable hc hb hs hv hcount
  have hu := hc.cluster_subsingleton_of_countable (hs.stableTail heq.subset)
    (hcount.mono heq.subset)
  obtain ⟨x, hx⟩ := hc.cluster_nonempty
  exact ⟨x, heq.subset hx, hc.tendsto_of_unique fun _ hy => hu hy hx⟩

end UniqueCFT.Selection
end
