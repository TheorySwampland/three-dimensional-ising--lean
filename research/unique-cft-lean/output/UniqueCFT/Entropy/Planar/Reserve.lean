module

public import UniqueCFT.Entropy.Planar.Corner

/-! Positive local events give mutually orthogonal projections, each of
which is injective on the full range of the reference update. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m v n : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {s t : Set α}

theorem zero_of_visible {f : α → ℂ} (hf : AEStronglyMeasurable[n] f μ)
    (hvis : ∀ t, MeasurableSet[n] t → μ (t ∩ s) = 0 → μ t = 0)
    (hz : ∀ᵐ ω ∂μ, ω ∈ s → f ω = 0) : f =ᵐ[μ] 0 := by
  let A := {ω | hf.mk f ω ≠ 0}
  have hA : MeasurableSet[n] A :=
    (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable measurable_const).compl
  have hn : μ A = 0 := by
    apply hvis A hA
    have hh : ∀ᵐ ω ∂μ, ω ∉ A ∩ s := by
      filter_upwards [hf.ae_eq_mk, hz] with ω he h
      exact fun hω => hω.1 (he.symm.trans (h hω.2))
    simp only [ae_iff, Classical.not_not] at hh
    exact hh
  exact hf.ae_eq_mk.trans (ae_iff.mpr hn)

variable [Fact (m ≤ m₀)]

theorem indicator_projection (hs : MeasurableSet[m] s) :
    IsStarProjection (RecordBound.indicator_one (μ := μ) hs).op := by
  let h := RecordBound.indicator_one (μ := μ) hs
  refine ⟨?_, h.selfAdjoint⟩
  change h.op * h.op = h.op
  rw [RecordBound.op_mul]
  apply RecordBound.op_congr
  filter_upwards with ω
  by_cases hw : ω ∈ s <;> simp [hw]

theorem disjoint_indicator (hs : MeasurableSet[m] s) (ht : MeasurableSet[m] t)
    (hd : Disjoint s t) :
    (RecordBound.indicator_one (μ := μ) hs).op * (RecordBound.indicator_one (μ := μ) ht).op = 0 := by
  rw [RecordBound.op_mul]
  apply operator_ext
  intro x
  refine (((RecordBound.indicator_one hs).mul (RecordBound.indicator_one ht)).op_ae x).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  filter_upwards with ω
  by_cases hw : ω ∈ s
  · simp [Set.disjoint_left.mp hd hw]
  · simp [hw]

theorem visible_injective (hs : MeasurableSet[m] s)
    (hvis : ∀ t, MeasurableSet[n] t → μ (t ∩ s) = 0 → μ t = 0)
    {x : Space m μ} (hx : AEStronglyMeasurable[n] x.val μ)
    (hz : (RecordBound.indicator_one (μ := μ) hs).op x = 0) : x = 0 := by
  apply eq_of_ae
  refine (zero_of_visible hx hvis ?_).trans (Lp.coeFn_zero ℂ 2 μ).symm
  have he := (RecordBound.indicator_one (μ := μ) hs).op_ae x
  rw [hz] at he
  filter_upwards [he, Lp.coeFn_zero ℂ 2 μ] with ω h h₀
  intro hω
  simpa [hω] using h.symm.trans h₀

namespace Correction

variable [IsFiniteMeasure μ] {q : α → ℝ} (h : Correction m n μ q)

theorem reserve (hv : v ≤ m)
    (he : ∀ N : ℕ, ∃ s : Fin N → Set α, (∀ i, MeasurableSet[v] (s i)) ∧
      (∀ i j, i ≠ j → Disjoint (s i) (s j)) ∧
      ∀ i t, MeasurableSet[n] t → μ (t ∩ s i) = 0 → μ t = 0) :
    Reserve h.op (h.stage v) := by
  intro N
  obtain ⟨s, hs, hd, hpos⟩ := he N
  let f (i : Fin N) := RecordBound.indicator_one (μ := μ) (hv _ (hs i))
  refine ⟨fun i => (f i).op, fun i => h.reading_mem
    ⟨_, f i, (RecordBound.indicator_one (μ := μ) (hs i)).measurable, rfl⟩,
    fun i => indicator_projection (hv _ (hs i)),
    fun i j hij => disjoint_indicator (hv _ (hs i)) (hv _ (hs j)) (hd i j hij), ?_⟩
  intro i x hx
  let y := h.op x
  have hy : h.op y = y := DFunLike.congr_fun h.starProjection.isIdempotentElem.eq x
  have hz : (f i).op (h.inverse.op y) = 0 := by
    change ((f i).op * h.inverse.op) y = _
    rw [((f i).op_commute h.inverse).eq]
    exact (congrArg h.inverse.op hx).trans (map_zero h.inverse.op)
  have hu := visible_injective (hv _ (hs i)) (hpos i) ((h.fixed_iff y).mp hy) hz
  have hh := congrArg h.root.op hu
  change (h.root.op * h.inverse.op) y = _ at hh
  rw [h.root_inverse, map_zero] at hh
  exact hh

end Correction
end UniqueCFT.Entropy.Planar
end
