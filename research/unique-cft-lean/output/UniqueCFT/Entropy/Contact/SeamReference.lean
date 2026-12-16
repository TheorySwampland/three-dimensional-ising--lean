module

public import UniqueCFT.Entropy.Contact.SeamRectangle
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Restrict a corrected conditional law to a smaller update. The larger
exterior F and the added record G jointly read the smaller exterior E.
The correction leaves the G-conditional law on the window unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {V F E H G m₀ : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {q f : α → ℝ}

theorem Reference.rect (h : Reference μ V F H q)
    (hV : V ≤ m₀) (hF : F ≤ m₀) (hq : RecordBound μ m₀ q) (hf : RecordBound μ V f)
    {s t : Set α} (hs : MeasurableSet[F] s) (ht : MeasurableSet[V] t) :
    (∫ ω in s ∩ t, (f * q) ω ∂μ) = ∫ ω in s, μ[t.indicator f | H] ω ∂μ := by
  have htest := hf.indicator ht
  have hh : μ[t.indicator f * q | F] =ᵐ[μ] μ[t.indicator f | H] :=
    h _ htest.measurable htest.bound
  have he : t.indicator (f * q) = t.indicator f * q := by
    funext x
    by_cases hx : x ∈ t <;> simp [hx]
  rw [← setIntegral_indicator (hV _ ht), he,
    ← setIntegral_condExp hF (((htest.mono hV).mul hq).integrable le_rfl) hs]
  exact integral_congr_ae (ae_restrict_of_ae hh)

theorem Reference.smaller (h : Reference μ V F H q)
    (hjoin : JointEvents μ E F G) (hV : V ≤ m₀) (hE : E ≤ m₀)
    (hF : F ≤ E) (hG : G ≤ E) (hGV : G ≤ V) (hH : H ≤ G)
    (hq : RecordBound μ m₀ q) (hf : RecordBound μ V f) :
    μ[f * q | E] =ᵐ[μ] μ[f | G] * μ[q | E] := by
  have h₁ := ((hf.mono hV).mul hq).integrable le_rfl
  have h₂ := (((hf.cond G).mono (hG.trans hE)).mul hq).integrable le_rfl
  refine (hjoin.cond_eq hE (hF.trans hE) (hG.trans hE) h₁ h₂ ?_).trans
    (condExp_mul_of_aestronglyMeasurable_left ((hf.cond G).mono hG).measurable h₂
      (hq.integrable le_rfl))
  intro s t hs ht
  rw [h.rect hV (hF.trans hE) hq hf hs (hGV _ ht),
    h.rect hV (hF.trans hE) hq ((hf.cond G).mono hGV) hs (hGV _ ht)]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  exact (condExp_condExp_of_le hH (hG.trans hE)).symm.trans
    (condExp_congr_ae (condExp_indicator (hf.integrable hV) ht))

end UniqueCFT.Entropy.Planar
end
