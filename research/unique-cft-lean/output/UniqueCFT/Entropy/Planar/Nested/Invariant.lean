module

public import UniqueCFT.Entropy.Planar.Nested.Events
public import UniqueCFT.Entropy.Planar.Nested.Change

/-! An operator commuting with the large stage leaves the large
corrected exterior invariant. Commutation with the added record extends
invariance to the smaller exterior by totality of joint indicators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set
variable {α : Type*} {m V E F G : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)]
    {q : α → ℝ} {T : Op (Space m μ)}

private theorem adapted_indicator {s : Set α} (hs : MeasurableSet[F] s) (hf : F ≤ m) :
    ∃ x : Space m μ, AEStronglyMeasurable[F] x.val μ ∧
      x.val =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := by
  let g := ((RecordBound.indicator_one (μ := μ) hs).mono hf)
  let x := g.op (vacuum m μ)
  have hx : x.val =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := by
    filter_upwards [g.op_ae (vacuum m μ),vacuum_ae m μ] with ω h₁ h₂
    unfold x
    rw [h₁,h₂]
    by_cases h : ω ∈ s <;> simp [h]
  exact ⟨x,(stronglyMeasurable_const.indicator hs).aestronglyMeasurable.congr hx.symm,hx⟩

/-- It is enough to test the ambient operator after one extra reading
of G on an arbitrary vector from F. -/
theorem JointEvents.operator_zero_readings (h : JointEvents μ E F G)
    (he : E ≤ m) (hf : F ≤ E) (hg : G ≤ E)
    (ht : ∀ y : Space m μ, AEStronglyMeasurable[F] y.val μ →
      ∀ D ∈ readings m G μ, T (D y) = 0)
    {x : Space m μ} (hx : AEStronglyMeasurable[E] x.val μ) :
    T x = 0 := by
  apply h.operator_zero he hf hg _ hx
  intro s t hs ht'
  obtain ⟨y,hy,hy'⟩ := adapted_indicator (μ := μ) hs (hf.trans he)
  let f := RecordBound.indicator_one (μ := μ) ht'
  let g := f.mono (hg.trans he)
  refine ⟨g.op y,?_,?_⟩
  · filter_upwards [g.op_ae y,hy'] with ω h₁ h₂
    rw [h₁,h₂]
    by_cases hs' : ω ∈ s <;> by_cases ht' : ω ∈ t <;> simp [hs',ht']
  · exact ht y hy _ ⟨_,g,f.measurable,rfl⟩

theorem JointEvents.invariant (h : JointEvents μ E F G) (he : E ≤ m) (hf : F ≤ E) (hg : G ≤ E)
    (hF : ∀ x : Space m μ, AEStronglyMeasurable[F] x.val μ → AEStronglyMeasurable[F] (T x).val μ)
    (hG : ∀ D ∈ readings m G μ, Commute D T)
    {x : Space m μ} (hx : AEStronglyMeasurable[E] x.val μ) :
    AEStronglyMeasurable[E] (T x).val μ := by
  let B := projection μ he * T - T
  have hz : B x = 0 := by
    apply h.operator_zero_readings he hf hg _ hx
    intro y hy D hD
    have hcomm : T (D y) = D (T y) := congrArg (fun a : Op (Space m μ) => a y)
      (hG D hD).eq.symm
    obtain ⟨f,g,hm,rfl⟩ := hD
    have had : AEStronglyMeasurable[E] (g.op (T y)).val μ :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hm.mono hg)).mul
        ((hF y hy).mono hf)).congr (g.op_ae _).symm
    change projection μ he (T (g.op y)) - T (g.op y) = 0
    rw [hcomm,(projection_fixed_iff μ he _).mpr had,sub_self]
  exact (projection_fixed_iff μ he _).mp (sub_eq_zero.mp hz)

namespace Correction

omit [IsFiniteMeasure μ] in
theorem inverse_root_apply (h : Correction m F μ q) (x : Space m μ) :
    h.inverse.op (h.root.op x) = x :=
  congrArg (fun a : Op (Space m μ) => a x) h.inverse_root

omit [IsFiniteMeasure μ] in
theorem root_inverse_apply (h : Correction m F μ q) (x : Space m μ) :
    h.root.op (h.inverse.op x) = x :=
  congrArg (fun a : Op (Space m μ) => a x) h.root_inverse

/-- The root correction is used only to change coordinates in the
ambient space. Commutation is required only with local operators. -/
theorem exterior_invariant (h : Correction m F μ q) (he : E ≤ m) (hf : F ≤ E)
    (hg : G ≤ E) (hv : G ≤ V) (hj : JointEvents μ E F G)
    (ht : T ∈ (h.stage V).commutant) {x : Space m μ}
    (hx : AEStronglyMeasurable[E] (h.inverse.op x).val μ) :
    AEStronglyMeasurable[E] (h.inverse.op (T x)).val μ := by
  let S := h.inverse.op * T * h.root.op
  have hs (y : Space m μ) (hy : AEStronglyMeasurable[F] y.val μ) :
      AEStronglyMeasurable[F] (S y).val μ := by
    apply (h.fixed_iff (T (h.root.op y))).mp
    have hc : h.op (T (h.root.op y)) = T (h.op (h.root.op y)) :=
      congrArg (fun a : Op (Space m μ) => a (h.root.op y))
        (VonNeumannAlgebra.mem_commutant_iff.mp ht _ h.mem_stage)
    exact hc.trans (congrArg T (h.fixes hy))
  have hc (D : Op (Space m μ)) (hd : D ∈ readings m G μ) : Commute D S := by
    have hdt : Commute D T :=
      VonNeumannAlgebra.mem_commutant_iff.mp ht _ (h.reading_mem (readings_mono hv hd))
    obtain ⟨_,g,_,rfl⟩ := hd
    exact ((g.op_commute h.inverse).mul_right hdt).mul_right (g.op_commute h.root)
  have hh := hj.invariant he hf hg hs hc hx
  change AEStronglyMeasurable[E] (h.inverse.op (T (h.root.op (h.inverse.op x)))).val μ at hh
  rwa [h.root_inverse_apply] at hh

end Correction
end UniqueCFT.Entropy.Planar
end
