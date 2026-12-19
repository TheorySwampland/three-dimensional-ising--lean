module

public import StressTensor.IsingIII.Generation.Multiplier.Basic

/-! Events on which a self-adjoint operator preserves vanishing form a
σ-algebra. Its event multipliers commute with the operator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Multiplier

open MeasureTheory Filter Set UniqueCFT.Entropy.Planar
open scoped InnerProductSpace

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {P : Space m μ →L[ℂ] Space m μ} {s : Set α}

def PreservesZero (P : Space m μ →L[ℂ] Space m μ) (s : Set α) : Prop :=
  ∀ x : Space m μ, (∀ᵐ w ∂μ, w ∈ s → x.val w = 0) →
    ∀ᵐ w ∂μ, w ∈ s → (P x).val w = 0

variable [Fact (m ≤ m₀)]

theorem indicator_ae (hs : MeasurableSet[m] s) (x : Space m μ) :
    ((RecordBound.indicator_one (μ := μ) hs).op x).val =ᵐ[μ] s.indicator x.val := by
  filter_upwards [(RecordBound.indicator_one (μ := μ) hs).op_ae x] with w hw
  by_cases h : w ∈ s <;> simpa [h] using hw

theorem indicator_zero (hs : MeasurableSet[m] s) (x : Space m μ) :
    (RecordBound.indicator_one (μ := μ) hs).op x = 0 ↔
      ∀ᵐ w ∂μ, w ∈ s → x.val w = 0 := by
  constructor
  · intro he
    have hx := indicator_ae hs x
    rw [he] at hx
    filter_upwards [hx, Lp.coeFn_zero ℂ 2 μ] with w hw h₀
    intro h
    rw [indicator_of_mem h] at hw
    exact hw.symm.trans h₀
  · intro he
    apply eq_of_ae
    refine (indicator_ae hs x).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm)
    filter_upwards [he] with w hw
    by_cases h : w ∈ s
    · exact (indicator_of_mem h _).trans (hw h)
    · exact indicator_of_notMem h _

theorem PreservesZero.commute (hl : PreservesZero P s) (hp : IsSelfAdjoint P)
    (hs : MeasurableSet[m] s) : Commute P (RecordBound.indicator_one (μ := μ) hs).op := by
  let T := (RecordBound.indicator_one (μ := μ) hs).op
  have ht : IsSelfAdjoint T := (RecordBound.indicator_one (μ := μ) hs).selfAdjoint
  have he : T * P = T * P * T := by
    apply ContinuousLinearMap.ext
    intro x
    have hz : T (P (x - T x)) = 0 := by
      apply (indicator_zero hs _).mpr
      apply hl
      filter_upwards [Lp.coeFn_sub x.val (T x).val, indicator_ae hs x] with w hw hT
      intro h
      change (x.val - (T x).val) w = 0
      change (T x).val w = _ at hT
      rw [hw, Pi.sub_apply, hT, indicator_of_mem h, sub_self]
    rw [map_sub, map_sub] at hz
    exact sub_eq_zero.mp hz
  have hi (x : Space m μ) : T (P x) = T (P (T x)) := DFunLike.congr_fun he x
  have hsP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp).apply_clm
  have hsT := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ht).apply_clm
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪P (T x), y⟫_ℂ = ⟪T (P x), y⟫_ℂ
  rw [hi x, hsT (P (T x)), hsP (T x) (T y), hsT x (P (T y)), ← hi y,
    hsP (T x) y, hsT x (P y)]

theorem PreservesZero.compl (hl : PreservesZero P s) (hp : IsSelfAdjoint P)
    (hs : MeasurableSet[m] s) : PreservesZero P sᶜ := by
  intro x hx
  let T := (RecordBound.indicator_one (μ := μ) hs).op
  have he : T x = x := by
    apply eq_of_ae
    refine (indicator_ae hs x).trans ?_
    filter_upwards [hx] with w hw
    by_cases h : w ∈ s
    · exact indicator_of_mem h _
    · exact (indicator_of_notMem h _).trans (hw h).symm
  have ht : T (P x) = P x := (DFunLike.congr_fun (hl.commute hp hs).eq x).symm.trans
    (congrArg P he)
  have hu := indicator_ae hs (P x)
  change (T (P x)).val =ᵐ[μ] _ at hu
  rw [ht] at hu
  filter_upwards [hu] with w hw
  exact fun h => hw.trans (indicator_of_notMem h _)

/-- The record of all plane events whose zero subspaces are invariant. -/
abbrev record (P : Space m μ →L[ℂ] Space m μ) (hp : IsSelfAdjoint P) : MeasurableSpace α where
  MeasurableSet' s := MeasurableSet[m] s ∧ PreservesZero P s
  measurableSet_empty := ⟨MeasurableSpace.measurableSet_empty m,
    fun _ _ => ae_of_all _ fun _ h => False.elim h⟩
  measurableSet_compl _ hs := ⟨hs.1.compl, hs.2.compl hp hs.1⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun i => (hf i).1, ?_⟩
    intro x hx
    have he : ∀ᵐ w ∂μ, ∀ i, w ∈ f i → (P x).val w = 0 :=
      ae_all_iff.mpr fun i => (hf i).2 x (hx.mono fun _ hw h => hw (mem_iUnion.mpr ⟨i,h⟩))
    filter_upwards [he] with w hw
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hw i hi

theorem record_le (hp : IsSelfAdjoint P) : record P hp ≤ m := fun _ hs => hs.1

end StressTensor.IsingIII.Generation.Multiplier
end
