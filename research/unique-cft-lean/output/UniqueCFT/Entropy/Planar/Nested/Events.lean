module

public import UniqueCFT.Entropy.Planar.Total
public import UniqueCFT.Entropy.Contact.SeamRectangle

/-! Joint records modulo null events. The mixed indicator tests are
total in an exterior subspace of the original plane Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set
variable {α : Type*} {m E F G : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]

theorem JointEvents.lpMeas_le (h : JointEvents μ E F G) (he : E ≤ m₀)
    (hf : F ≤ E) (hg : G ≤ E) : lpMeas ℂ ℂ E 2 μ ≤ lpMeas ℂ ℂ (F ⊔ G) 2 μ := by
  intro x hx
  have hfg := sup_le hf hg
  have hi := (Lp.memLp x).integrable (by norm_num)
  have heq : μ[(x : α → ℂ) | F ⊔ G] =ᵐ[μ] (x : α → ℂ) := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' he
      (fun _ _ _ => integrable_condExp.integrableOn)
      (fun _ _ _ => hi.integrableOn) _
      (stronglyMeasurable_condExp.aestronglyMeasurable.mono hfg)
      (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
    intro s hs _
    obtain ⟨t,ht,he'⟩ := h s hs
    rw [setIntegral_congr_set he',setIntegral_congr_set (f := (x : α → ℂ)) he']
    exact setIntegral_condExp (hfg.trans he) hi ht
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr heq)

theorem JointEvents.of_lpMeas (h : lpMeas ℂ ℂ E 2 μ ≤ lpMeas ℂ ℂ (F ⊔ G) 2 μ)
    (he : E ≤ m₀) : JointEvents μ E F G := by
  intro s hs
  let x := indicatorConstLp 2 (he _ hs) (measure_ne_top μ s) (1 : ℂ)
  have hx : (x : α → ℂ) =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hm : x ∈ lpMeas ℂ ℂ E 2 μ := mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((stronglyMeasurable_const.indicator hs).aestronglyMeasurable.congr hx.symm)
  have ht := mem_lpMeas_iff_aestronglyMeasurable.mp (h hm)
  refine ⟨ht.mk _ ⁻¹' {(1 : ℂ)},ht.stronglyMeasurable_mk.measurable
    (MeasurableSet.singleton _),?_⟩
  filter_upwards [ht.ae_eq_mk,hx] with ω hω hω'
  change ω ∈ s ↔ ht.mk _ ω = 1
  rw [← hω,hω']
  by_cases h : ω ∈ s <;> simp [h]

variable [Fact (m ≤ m₀)]

/-- An ambient bounded operator annihilates every exterior vector once
it annihilates the indicators of mixed exterior events. -/
theorem JointEvents.operator_zero (h : JointEvents μ E F G)
    (he : E ≤ m) (hf : F ≤ E) (hg : G ≤ E)
    {T : Space m μ →L[ℂ] Space m μ}
    (ht : ∀ s t, MeasurableSet[F] s → MeasurableSet[G] t → ∃ y : Space m μ,
      y.val =ᵐ[μ] (s ∩ t).indicator (fun _ => (1 : ℂ)) ∧ T y = 0)
    {x : Space m μ} (hx : AEStronglyMeasurable[E] x.val μ) :
    T x = 0 := by
  let P := projection μ he
  have h₀ := he.trans (Fact.out : m ≤ m₀)
  have hz (z : Space m μ) : P (star T z) = 0 := by
    apply Subtype.ext
    change (P (star T z)).val = 0
    apply zero_of_intersections (hf.trans h₀) (hg.trans h₀)
      (h.lpMeas_le h₀ hf hg (mem_lpMeas_iff_aestronglyMeasurable.mpr (projection_adapted μ he _)))
    intro s t hs ht'
    obtain ⟨y,hy,hTy⟩ := ht s t hs ht'
    have hst := (hf _ hs).inter (hg _ ht')
    have hy' : P y = y := (projection_fixed_iff μ he y).mpr
      ((stronglyMeasurable_const.indicator hst).aestronglyMeasurable.congr hy.symm)
    have hid : y.val = indicatorConstLp 2 (h₀ _ hst) (measure_ne_top μ _) (1 : ℂ) :=
      Lp.ext (hy.trans indicatorConstLp_coeFn.symm)
    rw [← L2.inner_indicatorConstLp_one (h₀ _ hst) (measure_ne_top μ _),← hid]
    change inner ℂ y (P (star T z)) = 0
    have hp : star P = P := projection_star _ _
    rw [← hp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,hy',
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,hTy,inner_zero_left]
  have hp : star P = P := projection_star _ _
  have hx' : P x = x := (projection_fixed_iff μ he x).mpr hx
  have haux (z : Space m μ) : inner ℂ (T x) z = 0 := by
    have ht' : inner ℂ (T x) z = inner ℂ x (star T z) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    have hP : inner ℂ x (star T z) = inner ℂ (P x) (star T z) := by rw [hx']
    rw [ht',hP,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,hp,hz,inner_zero_right]
  exact inner_self_eq_zero.mp (haux _)

end UniqueCFT.Entropy.Planar
end
