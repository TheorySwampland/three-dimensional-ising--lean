module

public import UniqueCFT.Selection.Cluster
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The real-time cluster set remains connected for an asymptotically
stable orbit. The hypothesis is sequential and makes no assumption about
the behavior of the orbit on a fixed bounded time interval. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Metric Set
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X}

/-- Two sets covering a connected time interval and meeting it have
arbitrarily close representatives, with no regularity required of the sets. -/
theorem exists_close_pair {T A B : Set ℝ} (hc : IsPreconnected T)
    (hcover : T ⊆ A ∪ B) (hA : (T ∩ A).Nonempty) (hB : (T ∩ B).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ T ∩ A, ∃ s ∈ T ∩ B, dist s t < ε := by
  have ha := self_subset_thickening (half_pos hε) (T ∩ A)
  have hb := self_subset_thickening (half_pos hε) (T ∩ B)
  have hu : T ⊆ thickening (ε / 2) (T ∩ A) ∪ thickening (ε / 2) (T ∩ B) := by
    intro t ht
    exact (hcover ht).imp (fun h => ha ⟨ht, h⟩) (fun h => hb ⟨ht, h⟩)
  obtain ⟨t, hta⟩ := hA
  obtain ⟨s, hsb⟩ := hB
  obtain ⟨r, _, hra, hrb⟩ := hc _ _ isOpen_thickening isOpen_thickening hu
    ⟨t, hta.1, ha hta⟩ ⟨s, hsb.1, hb hsb⟩
  obtain ⟨u, hu', hru⟩ := mem_thickening_iff.mp hra
  obtain ⟨v, hv', hrv⟩ := mem_thickening_iff.mp hrb
  exact ⟨u, hu', v, hv', (dist_triangle_left v u r).trans_lt
    ((add_lt_add hrv hru).trans_eq (add_halves ε))⟩

/-- If both members of a closed cover are visited arbitrarily late,
the cluster set meets their intersection. -/
theorem CompactTail.cluster_inter_closed (h : CompactTail Y) (hs : StableTail Y)
    {U V : Set X} (hu : IsClosed U) (hv : IsClosed V)
    (hcover : ∀ᶠ t in atTop, Y t ∈ U ∪ V)
    (hU : ∃ᶠ t in atTop, Y t ∈ U) (hV : ∃ᶠ t in atTop, Y t ∈ V) :
    (clusterSet Y ∩ (U ∩ V)).Nonempty := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hcover
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he (n : ℕ) : ∃ t ∈ Ici (max T (n : ℝ)) ∩ (Y ⁻¹' U),
      ∃ s ∈ Ici (max T (n : ℝ)) ∩ (Y ⁻¹' V), dist s t < ε n :=
    exists_close_pair (T := Ici (max T (n : ℝ))) (A := Y ⁻¹' U) (B := Y ⁻¹' V)
      isPreconnected_Ici (fun _ ht => hT _ ((le_max_left _ _).trans ht))
      (frequently_atTop.mp hU _) (frequently_atTop.mp hV _) (hp n)
  choose t ht s hs' hd using he
  have ht' : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right _ _).trans (ht n).1) tendsto_natCast_atTop_atTop
  have hst : Tendsto (fun n => s n - t n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => abs_nonneg _) (fun n => by simpa only [Function.comp_apply, Real.dist_eq] using (hd n).le)
  obtain ⟨x, hx, k, hk, hy⟩ := h.extract ht'
  have hz := hs (t ∘ k) (s ∘ k) x (ht'.comp hk.tendsto_atTop) hy (hst.comp hk.tendsto_atTop)
  exact ⟨x, hx, hu.mem_of_tendsto hy (Eventually.of_forall fun n => (ht (k n)).2),
    hv.mem_of_tendsto hz (Eventually.of_forall fun n => (hs' (k n)).2)⟩

/-- A nonempty compact tail with stability under vanishing shifts has a
connected set of cluster points. A closed separation of the cluster set
would give a covering by the two closed nearest-side regions. -/
theorem CompactTail.cluster_connected (h : CompactTail Y) (hs : StableTail Y) :
    IsConnected (clusterSet Y) := by
  refine ⟨h.cluster_nonempty, isPreconnected_closed_iff.mpr ?_⟩
  rintro U V hu hv hcover ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_cases hxv : x ∈ V
  · exact ⟨x, hx, hxu, hxv⟩
  by_cases hyu : y ∈ U
  · exact ⟨y, hy, hyu, hyv⟩
  have hu' : U.Nonempty := ⟨x, hxu⟩
  have hv' : V.Nonempty := ⟨y, hyv⟩
  have hxu' : infDist x U < infDist x V := by
    rw [infDist_zero_of_mem hxu]
    exact (hv.notMem_iff_infDist_pos hv').mp hxv
  have hyv' : infDist y V < infDist y U := by
    rw [infDist_zero_of_mem hyv]
    exact (hu.notMem_iff_infDist_pos hu').mp hyu
  have hU := continuous_infDist_pt U
  have hV := continuous_infDist_pt V
  obtain ⟨z, hz, hzu, hzv⟩ := h.cluster_inter_closed hs (isClosed_le hU hV)
    (isClosed_le hV hU) (Eventually.of_forall fun t => le_total _ _)
    ((frequently_of_mem_clusterSet hx
      ((hU.tendsto x).eventually_lt (hV.tendsto x) hxu')).mono fun _ ht => ht.le)
    ((frequently_of_mem_clusterSet hy
      ((hV.tendsto y).eventually_lt (hU.tendsto y) hyv')).mono fun _ ht => ht.le)
  have he : infDist z U = infDist z V := le_antisymm hzu hzv
  rcases hcover hz with h1 | h2
  · exact ⟨z, hz, h1, (hv.mem_iff_infDist_zero hv').mpr (he.symm.trans (infDist_zero_of_mem h1))⟩
  · exact ⟨z, hz, (hu.mem_iff_infDist_zero hu').mpr (he.trans (infDist_zero_of_mem h2)), h2⟩

/-- On a preconnected set, a continuous real observable with image of
empty interior must be constant. It need only be defined continuously on
the set itself. -/
theorem eq_of_empty_interior {T : Type*} [TopologicalSpace T] {S : Set T}
    (hc : IsPreconnected S) {f : T → ℝ}
    (hf : ContinuousOn f S) (he : interior (f '' S) = ∅)
    {x y : T} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hnot {u v : T} (hu : u ∈ S) (hv : v ∈ S) : ¬ f u < f v := by
    intro h
    obtain ⟨t, hut, htv⟩ := exists_between h
    have ht : t ∈ interior (f '' S) :=
      interior_maximal (Ioo_subset_Icc_self.trans (hc.intermediate_value hu hv hf))
        isOpen_Ioo ⟨hut, htv⟩
    exact (Set.notMem_empty t) (he ▸ ht)
  exact le_antisymm (le_of_not_gt (hnot hy hx)) (le_of_not_gt (hnot hx hy))

/-- It suffices to separate each pair of distinct candidate limits by one
continuous real observable whose values on the candidate set contain no
interval. The observable may depend on the pair. -/
theorem CompactTail.cluster_subsingleton_of_readings (h : CompactTail Y) (hs : StableTail Y)
    (hsep : ∀ x ∈ clusterSet Y, ∀ y ∈ clusterSet Y, x ≠ y →
      ∃ f : X → ℝ, ContinuousOn f (clusterSet Y) ∧
        interior (f '' clusterSet Y) = ∅ ∧ f x ≠ f y) :
    (clusterSet Y).Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨f, hf, he, hxy⟩ := hsep x hx y hy hne
  exact hxy (eq_of_empty_interior (h.cluster_connected hs).isPreconnected hf he hx hy)

/-- A countable cluster set cannot carry a nonconstant connected orbit of
limiting states. No uniform separation of the candidates is assumed. -/
theorem CompactTail.cluster_subsingleton_of_countable (h : CompactTail Y) (hs : StableTail Y)
    (hc : (clusterSet Y).Countable) : (clusterSet Y).Subsingleton := by
  apply h.cluster_subsingleton_of_readings hs
  intro x _ y _ hxy
  refine ⟨fun z => dist z x, (continuous_id.dist continuous_const).continuousOn, ?_, ?_⟩
  · exact interior_eq_empty_iff_dense_compl.mpr ((hc.image _).dense_compl ℝ)
  · simp [Ne.symm hxy]

/-- A countable set of possible subsequential limits already forces
full convergence for a stable, relatively compact tail. -/
theorem CompactTail.tendsto_of_countable (h : CompactTail Y) (hs : StableTail Y)
    (hc : (clusterSet Y).Countable) : ∃ x : X, Tendsto Y atTop (𝓝 x) :=
  h.tendsto_of_subsingleton (h.cluster_subsingleton_of_countable hs hc)

end UniqueCFT.Selection
