module

public import UniqueCFT.Entropy.Planar.Split.WeightCommon
public import UniqueCFT.Entropy.Contact.SeamWeight
import Mathlib.Tactic.Ring

/-!
# A bounded positive split weight on the two rings

First condition a weighted exterior indicator on the inner record.
Its expectation is the constant exterior mass, by the identities on
rectangles. Pulling out an arbitrary bounded inner reading then gives
the required conditional expectation in the opposite direction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {E F Z : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {u q w f : α → ℝ}

namespace SplitWeight

theorem balanced_prediction (he : E ≤ m₀) (hz : Z ≤ m₀)
    (hw : RecordBound μ m₀ w) (hq : RecordBound μ m₀ q)
    (h : ∀ s, MeasurableSet[E] s → Balanced μ Z q w s)
    {t : Set α} (ht : MeasurableSet[Z] t) :
    μ[t.indicator (w*q) | E] =ᵐ[μ] fun _ => μ.real t := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq he
    (((hw.mul hq).indicator (hz t ht)).integrable le_rfl)
    (fun _ _ _ => (integrable_const _).integrableOn) ?_ aestronglyMeasurable_const).symm
  intro s hs _
  rw [setIntegral_const, smul_eq_mul, setIntegral_indicator (hz t ht), inter_comm]
  exact (h _ hs _ ht).symm

theorem balanced_conditional (he : E ≤ m₀) (hz : Z ≤ m₀)
    (hw : RecordBound μ m₀ w) (hq : RecordBound μ m₀ q)
    (h : ∀ s, MeasurableSet[E] s → Balanced μ Z q w s)
    (hf : RecordBound μ E f) :
    μ[f*(w*q) | Z] =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  have hf' := hf.mono he
  refine (ae_eq_condExp_of_forall_setIntegral_eq hz
    ((hf'.mul (hw.mul hq)).integrable le_rfl)
    (fun _ _ _ => (integrable_const _).integrableOn) ?_ aestronglyMeasurable_const).symm
  intro t ht _
  have hm := hz t ht
  have hh := (hw.mul hq).indicator hm
  have hprod := condExp_mul_of_aestronglyMeasurable_left hf.measurable
    ((hf'.mul hh).integrable le_rfl) (hh.integrable le_rfl)
  have hp := hprod.trans ((EventuallyEq.rfl (f := f)).mul
    (balanced_prediction he hz hw hq h ht))
  have hfun : t.indicator (f * (w*q)) = f * t.indicator (w*q) := by
    funext x
    by_cases hx : x ∈ t <;> simp [hx]
  rw [setIntegral_const, smul_eq_mul, ← integral_indicator hm, hfun,
    ← integral_condExp he (f := f * t.indicator (w*q)), integral_congr_ae hp]
  simp only [Pi.mul_apply, integral_mul_const, mul_comm]

end SplitWeight

/-- The weight is simultaneously local on both rings and can be used
with every bounded reading of the inner record. -/
theorem exists_split_weight (he : E ≤ m₀) (hf : F ≤ Z) (hz : Z ≤ m₀)
    (hu : RecordBound μ m₀ u) (hl : ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, b ≤ u x)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ s t, MeasurableSet[E] s → MeasurableSet[Z] t →
      μ.real s * μ.real t ≤ C * μ.real (s ∩ t) ∧ μ.real (s ∩ t) ≤ C * (μ.real s * μ.real t))
    (h : ∀ f : α → ℝ, RecordBound μ E f → AEStronglyMeasurable[F] (μ[f * (u*u) | Z]) μ) :
    ∃ W : α → ℝ, RecordBound μ (E ⊔ F) W ∧ (∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, b ≤ W x) ∧
      ∀ f : α → ℝ, RecordBound μ E f →
        μ[f * ((W*u)*(W*u)) | Z] =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  obtain ⟨l,r,p⟩ := SplitWeight.exists_cell_law he hf hz hu hl hc h
  obtain ⟨w,hw,hb⟩ := p.common
  have hr := one_div_pos.mpr p.upper
  let W x := Real.sqrt (w x)
  refine ⟨W,(hw.record p.upper).root,
    ⟨_, Real.sqrt_pos.mpr hr, hw.interval.mono fun _ hx => Real.sqrt_le_sqrt hx.1⟩,?_⟩
  intro f hF
  have heq : (W*u)*(W*u) =ᵐ[μ] w*(u*u) := by
    filter_upwards [hw.interval] with x hx
    have hs := Real.sq_sqrt (hr.le.trans hx.1)
    simp only [Pi.mul_apply, W]
    rw [← sq, mul_pow, hs, sq]
  exact (condExp_congr_ae ((EventuallyEq.rfl (f := f)).mul heq)).trans
    (SplitWeight.balanced_conditional he hz ((hw.record p.upper).mono p.join_le)
      (hu.mul hu) hb hF)

end UniqueCFT.Entropy.Planar
end
