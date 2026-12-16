module

public import UniqueCFT.Entropy.Mutual.ExteriorInfo
public import UniqueCFT.Entropy.Mutual.ExteriorDecay
public import Mathlib.Order.Filter.Curry

/-! Every fixed finite region decouples from the growing exterior.
The outer buffer is sent to infinity after taking the finite-volume
limit. A uniform product bound is needed only for large buffers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open MeasureTheory Filter
open scoped Topology

variable {I ι : Type*} [DecidableEq ι] {l : Filter I} {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {v : I → Finset ι}

/-- Uniform control for the exterior of every sufficiently large buffer. -/
def BufferBound (l : Filter I) (μ : I → ProbabilityMeasure (ι → Bool)) (v : I → Finset ι) :
    Prop :=
  ∀ s : Finset ι, ∃ C, ∀ᶠ t : Finset ι in atTop, ∀ᶠ i in l,
    ProductBound (finiteJoint (μ i) (v i)
      (show Disjoint s (v i \ (s ∪ t)) from
        disjoint_sdiff_self_right.mono_left Finset.subset_union_left)) C

theorem exterior_separation (hp : PureState ν) (hv : Tendsto v l atTop)
    (hl : ∀ s x y, Tendsto (fun i => reduction (μ i) s (v i \ s) x y) l
      (𝓝 (localState ν s x y))) (s : Finset ι) :
    Separation ((atTop : Filter (Finset ι)).curry l) ν (fun p => μ p.2) (fun p => v p.2)
      (fun p => v p.2 \ (s ∪ p.1)) := by
  refine ⟨hp, ?_, ?_⟩
  · intro a x y
    have ht : Tendsto Prod.snd ((atTop : Filter (Finset ι)).curry l) l :=
      fun _ hu => eventually_curry_iff.mpr (Eventually.of_forall fun _ => hu)
    exact (hl a x y).comp ht
  · intro a
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_ge_atTop a] with t ht
    filter_upwards [hv.eventually (eventually_ge_atTop a)] with i hi
    exact ⟨disjoint_sdiff_self_right.mono_left (ht.trans Finset.subset_union_right),
      Finset.union_subset hi Finset.sdiff_subset⟩

theorem BufferBound.decay [l.NeBot] (h : BufferBound l μ v) (hp : PureState ν)
    (hv : Tendsto v l atTop) (hl : ∀ s x y, Tendsto (fun i => reduction (μ i) s (v i \ s) x y) l
      (𝓝 (localState ν s x y))) (he : ∀ s,
      Tendsto (fun i => finiteEntropy (μ i) (v i) s) l (𝓝 (regionEntropy ν s))) :
    ExteriorDecay (regionEntropy ν) := by
  intro s
  obtain ⟨C, hc⟩ := h s
  have ht := (exterior_separation hp hv hl s).tendsto_cmi
    (s := s) (fun _ => disjoint_sdiff_self_right.mono_left Finset.subset_union_left)
    (C := C) (eventually_curry_iff.mpr hc)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ho := eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε))
  filter_upwards [ho, eventually_ge_atTop s] with t hbound hst
  simp only [Finset.union_eq_right.mpr (show s ⊆ t from hst), Real.dist_eq, sub_zero] at hbound
  rw [Real.dist_eq, sub_zero]
  exact (le_of_tendsto
    (tendsto_exterior_of_finiteEntropy ν μ v hv hst he).abs
    (hbound.mono fun _ hi => hi.le)).trans_lt (half_lt_self hε)

end UniqueCFT.Entropy.Mutual.Remote
end
