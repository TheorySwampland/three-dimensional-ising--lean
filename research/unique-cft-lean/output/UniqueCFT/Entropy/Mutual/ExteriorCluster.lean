module

public import UniqueCFT.Entropy.Mutual.ExteriorMass

/-! Pure local limits decouple every fixed local pair of entries from
arbitrary remote effects. The distant set and the matrix dimension are
allowed to vary with the index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix MeasureTheory Filter
open scoped Topology ComplexOrder

variable {I ι : Type*} [DecidableEq ι]

/-- Local convergence to a pure state, with a second observation
escaping all fixed finite regions. -/
structure Separation (l : Filter I) (ν : ProbabilityMeasure (ι → Bool))
    (μ : I → ProbabilityMeasure (ι → Bool)) (v b : I → Finset ι) : Prop where
  pure : PureState ν
  localLimit : ∀ s x y, Tendsto (fun i => reduction (μ i) s (v i \ s) x y) l
    (𝓝 (localState ν s x y))
  away : ∀ s, ∀ᶠ i in l, Disjoint s (b i) ∧ s ∪ b i ⊆ v i

namespace Separation

variable {l : Filter I} {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {v b : I → Finset ι} {s : Finset ι}

theorem tendsto_effect (h : Separation l ν μ v b) (hd : ∀ i, Disjoint s (b i))
    (T : ∀ i, Matrix (Pattern (b i)) (Pattern (b i)) ℂ) (hT : ∀ i, Effect (T i))
    (x y : Pattern s) :
    Tendsto (fun i => post (finiteJoint (μ i) (v i) (hd i) -
      product (finiteJoint (μ i) (v i) (hd i))) (T i) x y) l (𝓝 0) := by
  let σ := fun i => selected (μ i) (v i) (b i) (T i)
  let ρ := fun i (a : Finset ι) => (reduction (μ i) a (v i \ a)).map Complex.ofReal
  have ho (a : Finset ι) : ∀ᶠ i in l,
      (σ i a).PosSemidef ∧ (ρ i a - σ i a).PosSemidef := by
    filter_upwards [h.away a] with i hi
    exact selected_order (μ i) hi.1 hi.2 (hT i)
  have hl (a : Finset ι) (u w : Pattern a) :
      Tendsto (fun i => ρ i a u w) l (𝓝 ((squareRootNet ν).density a u w)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (h.localLimit a u w)
  have he := h.pure.tendsto_dominated σ ρ
    (fun a => (ho a).mono fun _ hi => hi.1) (fun a => (ho a).mono fun _ hi => hi.2)
    hl (fun {_ _ c} d e u w => (h.away c).mono fun i hi =>
      selected_marginal (μ i) d e hi.1 hi.2 (T i) u w) s x y
  let m (i : I) := mass (μ i) (v i) (b i) (T i)
  let D (i : I) := ρ i s x y - (squareRootNet ν).density s x y
  have hD : Tendsto D l (𝓝 0) := by
    simpa only [sub_self] using (hl s x y).sub
      (tendsto_const_nhds (x := (squareRootNet ν).density s x y))
  have hm : Tendsto (fun i => m i * D i) l (𝓝 0) := by
    have hn := hD.norm
    rw [norm_zero] at hn
    apply squeeze_zero_norm' _ hn
    filter_upwards [h.away s] with i hi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mass_bound (μ i)
      (Finset.subset_union_right.trans hi.2) (hT i))
  have ht := he.sub hm
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.away s] with i hi
  change selected (μ i) (v i) (b i) (T i) s x y -
      m i * (squareRootNet ν).density s x y - m i * D i = _
  rw [post_centered, ← mass_trace (μ i) (hd i) hi.2,
    traceRight_finiteJoint (μ i) _ (hd i) hi.2, selected_eq (μ i) (hd i)]
  simp only [m, D, ρ, Matrix.map_apply]
  ring

end Separation
end UniqueCFT.Entropy.Mutual.Remote
end
