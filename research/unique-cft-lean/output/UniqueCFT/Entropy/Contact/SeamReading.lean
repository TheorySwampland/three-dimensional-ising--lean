module

public import UniqueCFT.Entropy.Contact.SeamEvent

/-! Generation of all bounded multipliers from event projections. Test
commutation on indicators, then use conditional expectation to pass to
the arbitrary bounded record without an operator approximation sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set
open scoped InnerProductSpace

variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] {s : Set α} {f : α → ℝ}
    {T : VonNeumannAlgebra (Space m μ)}

private def pairing (x y : Space m μ) (ω : α) : ℂ := ⟪x.val ω, y.val ω⟫_ℂ

omit [Fact (m ≤ m₀)] in
private theorem integrable_pairing (x y : Space m μ) :
    Integrable (pairing x y) μ :=
  MeasureTheory.L2.integrable_inner x.val y.val

private theorem pairing_reading (hf : RecordBound μ m f) (x y : Space m μ) :
    pairing x (hf.op y) =ᵐ[μ] f • pairing x y := by
  filter_upwards [hf.op_smul y] with ω hω
  change ⟪x.val ω, (hf.op y).val ω⟫_ℂ = f ω • ⟪x.val ω, y.val ω⟫_ℂ
  rw [hω]
  exact inner_smul_right_eq_smul _ _ (f ω)

private theorem inner_reading (hf : RecordBound μ m f) (x y : Space m μ) :
    ⟪x, hf.op y⟫_ℂ = ∫ ω, (f • pairing x y) ω ∂μ := by
  rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (pairing_reading hf x y)

private theorem inner_event (hs : MeasurableSet[m] s) (x y : Space m μ) :
    ⟪x, eventOp μ hs y⟫_ℂ = ∫ ω in s, pairing x y ω ∂μ := by
  rw [Submodule.coe_inner, MeasureTheory.L2.inner_def,
    ← integral_indicator ((Fact.out : m ≤ m₀) _ hs)]
  apply integral_congr_ae
  filter_upwards [eventOp_ae hs y] with ω hω
  by_cases hn : ω ∈ s <;> simp [hω, hn, pairing]

variable [IsFiniteMeasure μ]

theorem readings_mem_of_events (hn : n ≤ m)
    (hm : ∀ s : Set α, ∀ hs : MeasurableSet[n] s, eventOp μ (hn _ hs) ∈ T) :
    ∀ x ∈ readings m n μ, x ∈ T := by
  rintro _ ⟨g, hg, hgn, rfl⟩
  rw [← T.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro a ha
  have h₀ := hn.trans (Fact.out : m ≤ m₀)
  have hc (x y : Space m μ) :
      μ[pairing (star a x) y | n] =ᵐ[μ] μ[pairing x (a y) | n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h₀ (integrable_pairing x (a y))
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    have h : eventOp μ (hn _ hs) (a y) = a (eventOp μ (hn _ hs) y) :=
      congrArg (fun u : Space m μ →L[ℂ] Space m μ => u y)
        (VonNeumannAlgebra.mem_commutant_iff.mp ha _ (hm s hs))
    rw [setIntegral_condExp h₀ (integrable_pairing _ _) hs, ← inner_event (hn _ hs),
      ← inner_event (hn _ hs), h, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hi (x y : Space m μ) :
      ⟪x, hg.op y⟫_ℂ = ∫ ω, (g • μ[pairing x y | n]) ω ∂μ := by
    rw [inner_reading, ← integral_condExp h₀]
    exact integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left hgn
      ((integrable_pairing x (hg.op y)).congr (pairing_reading hg x y)) (integrable_pairing x y))
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, a (hg.op y)⟫_ℂ = ⟪x, hg.op (a y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hi, hi]
  exact integral_congr_ae ((EventuallyEq.rfl (f := g)).smul (hc x y))

/-- The input may generate the target record up to null sets only. -/
theorem readings_mem_of_generation {ι : Type*} {R : ι → MeasurableSpace α}
    (hn : n ≤ m) (hr : ∀ i, R i ≤ m)
    (hgen : ∀ s : Set α, MeasurableSet[n] s →
      ∃ t, MeasurableSet[⨆ i, R i] t ∧ s =ᵐ[μ] t)
    (hread : ∀ i, ∀ x ∈ readings m (R i) μ, x ∈ T) :
    ∀ x ∈ readings m n μ, x ∈ T := by
  have hle : (⨆ i, R i) ≤ eventSpace T :=
    iSup_le fun i => le_eventSpace (hr i) (hread i)
  apply readings_mem_of_events hn
  intro s hs
  obtain ⟨t, ht, he⟩ := hgen s hs
  obtain ⟨ht', hmem⟩ := hle _ ht
  rwa [eventOp_congr (hn _ hs) ht' he]

end UniqueCFT.Entropy.Planar
end
