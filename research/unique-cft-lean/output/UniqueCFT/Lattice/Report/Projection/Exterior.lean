module

public import UniqueCFT.Entropy.Planar.Split.WeightDensity
import UniqueCFT.Entropy.Contact.SeamIntersect

/-! Removing finitely many nearby factors leaves a positive weight
on a separated exterior record. The comparison of event probabilities
controls its prediction on the entire interior record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Set Filter Entropy.Planar

variable {α : Type*} {E F : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {C : ℝ} {f : α → ℝ}

theorem exterior_event (he : E ≤ m₀) (hf : F ≤ m₀)
    (hc : ∀ A B, MeasurableSet[E] A → MeasurableSet[F] B →
      μ.real (A ∩ B) ≤ C * (μ.real A * μ.real B))
    (hw : RecordBound μ F f) (hp : ∀ x, 0 ≤ f x)
    (A : Set α) (hA : MeasurableSet[E] A) :
    (∫ x in A, f x ∂μ) ≤ C * μ.real A * ∫ x, f x ∂μ := by
  let u := A.indicator (fun _ => (1 : ℝ))
  have hq : RecordBound μ m₀ (fun _ => (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const,1,.of_forall fun _ => le_of_eq abs_one⟩
  have hb : ∀ᵐ x ∂μ, μ[u | F] x ≤ C * μ.real A := by
    apply Eventually.mono (SplitWeight.bounded_cells (l := 0) (r := C) he hf hq A hA ?_)
      (fun _ h => h.2)
    intro B hB
    rw [setIntegral_const,smul_eq_mul,mul_one,zero_mul,zero_mul,mul_assoc]
    exact ⟨measureReal_nonneg,hc A B hA hB⟩
  have hu : RecordBound μ m₀ u := (RecordBound.indicator_one hA).mono he
  have hfi := hw.integrable hf
  have hu' : A.indicator f = f * u := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx,u]
  rw [← integral_indicator (he A hA),hu',← integral_condExp hf,
    integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hw.measurable
      (hu.mul_integrable hfi) (hu.integrable le_rfl)),
    mul_comm (C * μ.real A),← integral_mul_const]
  refine integral_mono_ae (((hu.cond F).mono hf).mul_integrable hfi) (hfi.mul_const _)
    (hb.mono fun x hx => ?_)
  exact mul_le_mul_of_nonneg_left hx (hp x)

theorem exterior_cond (he : E ≤ m₀) (hf : F ≤ m₀)
    (hc : ∀ A B, MeasurableSet[E] A → MeasurableSet[F] B →
      μ.real (A ∩ B) ≤ C * (μ.real A * μ.real B))
    (hw : RecordBound μ F f) (hp : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, μ[f | E] x ≤ C * ∫ y, f y ∂μ := by
  have h := SplitWeight.bounded_cells (l := 0) (r := C * ∫ y, f y ∂μ)
    (le_refl m₀) he (hw.mono hf) univ MeasurableSet.univ (by
      intro A hA
      rw [univ_inter,probReal_univ,mul_one,mul_one,zero_mul,
        mul_right_comm C (∫ y, f y ∂μ)]
      exact ⟨integral_nonneg hp,exterior_event he hf hc hw hp A hA⟩)
  simp only [indicator_univ,probReal_univ,mul_one] at h
  exact h.mono fun _ hx => hx.2

end UniqueCFT.Report.Projection
end
