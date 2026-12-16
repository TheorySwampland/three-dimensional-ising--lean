module

public import UniqueCFT.Entropy.Contact.SeamIntersect
public import UniqueCFT.Entropy.Contact.SeamReference

/-! Project a conditionally corrected exterior variable onto a bounded
reference window. Every smaller update which it ignores is still
invisible to that bounded-window prediction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {V F H G E m₀ : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {q f g : α → ℝ}

private theorem cond_right (hE : E ≤ m₀)
    (hf : Integrable f μ) (hfE : AEStronglyMeasurable[E] f μ)
    (hg : RecordBound μ m₀ g) :
    (∫ ω, (f * g) ω ∂μ) = ∫ ω, (f * μ[g | E]) ω ∂μ := by
  rw [← integral_condExp hE]
  exact integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hfE
    (hg.mul_integrable hf) (hg.integrable le_rfl))

theorem Reference.project (h : Reference μ V F H q)
    (hjoin : JointEvents μ E F G) (hV : V ≤ m₀) (hE : E ≤ m₀)
    (hF : F ≤ E) (hG : G ≤ E) (hGV : G ≤ V) (hH : H ≤ G)
    (hq : RecordBound μ m₀ q) (hf : Integrable f μ) (hfE : AEStronglyMeasurable[E] f μ) :
    AEStronglyMeasurable[G] (μ[f * q | V]) μ := by
  have hi := hq.mul_integrable hf
  have hG₀ := hG.trans hE
  have he : μ[f * q | G] =ᵐ[μ] μ[f * q | V] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hV hi
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      (stronglyMeasurable_condExp.aestronglyMeasurable.mono hGV)
    intro s hs _
    let u := s.indicator (fun _ => (1 : ℝ))
    have hu : RecordBound μ V u := RecordBound.indicator_one hs
    have he (a : α → ℝ) : s.indicator a = a * u := by
      funext ω
      by_cases hw : ω ∈ s <;> simp [hw, u]
    have h₁ := hu.mono hV
    have h₂ := (hu.cond G).mono hG₀
    have hc : (∫ ω, (f * (u * q)) ω ∂μ) = ∫ ω, (f * μ[u | G] * q) ω ∂μ := by
      rw [cond_right hE hf hfE (h₁.mul hq),
        cond_right hE (h₂.mul_integrable hf) (hfE.mul ((hu.cond G).mono hG).measurable) hq]
      apply integral_congr_ae
      filter_upwards [h.smaller hjoin hV hE hF hG hGV hH hq hu] with ω hω
      rw [Pi.mul_apply, hω, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, mul_assoc]
    rw [← integral_indicator (hV _ hs), ← integral_indicator (hV _ hs), he, he,
      mul_assoc f q u, mul_comm q u, hc, mul_right_comm f (μ[u | G]) q]
    have hleft := condExp_mul_of_aestronglyMeasurable_left
      (hf := (show AEStronglyMeasurable[G] (μ[f * q | G]) μ from
        stronglyMeasurable_condExp.aestronglyMeasurable))
      (h₁.mul_integrable integrable_condExp) (h₁.integrable le_rfl)
    have hright := condExp_mul_of_aestronglyMeasurable_right (hu.cond G).measurable
      (h₂.mul_integrable hi) hi
    rw [← integral_condExp hG₀, ← integral_condExp hG₀ (f := f * q * μ[u | G])]
    exact integral_congr_ae (hleft.trans hright.symm)
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr he

end UniqueCFT.Entropy.Planar
end
