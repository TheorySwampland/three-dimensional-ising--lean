module

public import UniqueCFT.Entropy.Contact.SeamRectangle
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! Intersection of two exterior records. The conditionally corrected
measure gives a product rule on rectangles. A positive lower bound on
the correction then removes the changed measure from the conclusion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {V F H E W m₀ : MeasurableSpace α} {μ : Measure α}
    {q f : α → ℝ}

theorem RecordBound.mul_integrable (h : RecordBound μ m₀ q) (hf : Integrable f μ) :
    Integrable (f * q) μ := by
  obtain ⟨K, hK⟩ := h.bound
  exact hf.mul_bdd h.measurable hK

variable [IsFiniteMeasure μ]

namespace Reference

private theorem integral_gap (h : Reference μ V F H q)
    (hV : V ≤ m₀) (hF : F ≤ m₀) (hH : H ≤ E) (hE : E ≤ F)
    (hq : RecordBound μ m₀ q) (hf : Integrable f μ) (hfF : AEStronglyMeasurable[F] f μ)
    {s t : Set α} (hs : MeasurableSet[E] s) (ht : MeasurableSet[V] t) :
    (∫ ω in s ∩ t, (f * q) ω ∂μ) =
      ∫ ω in s, (μ[f | E] * μ[t.indicator (fun _ => (1 : ℝ)) | H]) ω ∂μ := by
  let u := t.indicator (fun _ => (1 : ℝ))
  have hu : RecordBound μ V u := RecordBound.indicator_one ht
  have h₁ := (hu.mono hV).mul hq
  have h₂ := ((hu.cond H).mono hH).mono (hE.trans hF)
  have he : t.indicator (f * q) = f * (u * q) := by
    funext ω
    by_cases hω : ω ∈ t <;> simp [u, hω]
  have hh : μ[f * (u * q) | F] =ᵐ[μ] f * μ[u | H] :=
    (condExp_mul_of_aestronglyMeasurable_left hfF (h₁.mul_integrable hf)
      (h₁.integrable le_rfl)).trans
      ((EventuallyEq.rfl (f := f)).mul (h _ hu.measurable hu.bound))
  rw [← setIntegral_indicator (hV _ ht), he,
    ← setIntegral_condExp hF (h₁.mul_integrable hf) (hE _ hs)]
  refine (integral_congr_ae (ae_restrict_of_ae hh)).trans ?_
  rw [← setIntegral_condExp (hE.trans hF) (h₂.mul_integrable hf) hs]
  exact integral_congr_ae (ae_restrict_of_ae
    (condExp_mul_of_aestronglyMeasurable_right ((hu.cond H).mono hH).measurable
      (h₂.mul_integrable hf) hf))

/-- An F-measurable random variable which is also read by E and V
jointly is already E-measurable. Here H is the reference ring and
E is the common exterior left after both disjoint updates. -/
theorem intersect_real (h : Reference μ V F H q)
    (hV : V ≤ m₀) (hF : F ≤ m₀) (hW : W ≤ m₀) (hH : H ≤ E) (hE : E ≤ F) (hEW : E ≤ W)
    (hjoin : JointEvents μ W E V)
    (hq : RecordBound μ m₀ q) (hpos : ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ q ω)
    (hf : Integrable f μ) (hfF : AEStronglyMeasurable[F] f μ)
    (hfW : AEStronglyMeasurable[W] f μ) :
    AEStronglyMeasurable[E] f μ := by
  let g := μ[f | E]
  have hg : AEStronglyMeasurable[E] g μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have he : μ[f * q | W] =ᵐ[μ] μ[g * q | W] := by
    refine hjoin.cond_eq hW (hE.trans hF) hV (hq.mul_integrable hf)
      (hq.mul_integrable integrable_condExp) ?_
    intro s t hs ht
    rw [h.integral_gap hV hF hH hE hq hf hfF hs ht,
      h.integral_gap hV hF hH hE hq integrable_condExp (hg.mono hE) hs ht,
      condExp_of_stronglyMeasurable (hE.trans hF) stronglyMeasurable_condExp integrable_condExp]
  have hh : f * μ[q | W] =ᵐ[μ] g * μ[q | W] :=
    (condExp_mul_of_aestronglyMeasurable_left hfW (hq.mul_integrable hf)
      (hq.integrable le_rfl)).symm.trans (he.trans
        (condExp_mul_of_aestronglyMeasurable_left (hg.mono hEW)
          (hq.mul_integrable integrable_condExp) (hq.integrable le_rfl)))
  obtain ⟨l, hl, hq'⟩ := hpos
  have hlow := condExp_mono (m := W) (integrable_const l) (hq.integrable le_rfl) hq'
  rw [condExp_const hW] at hlow
  apply hg.congr
  filter_upwards [hh, hlow] with ω hω hlo
  exact mul_right_cancel₀ (hl.trans_le hlo).ne' hω.symm

theorem intersect (h : Reference μ V F H q)
    (hV : V ≤ m₀) (hF : F ≤ m₀) (hW : W ≤ m₀) (hH : H ≤ E) (hE : E ≤ F) (hEW : E ≤ W)
    (hjoin : JointEvents μ W E V)
    (hq : RecordBound μ m₀ q) (hpos : ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ q ω)
    {x : α → ℂ} (hx : Integrable x μ) (hxF : AEStronglyMeasurable[F] x μ)
    (hxW : AEStronglyMeasurable[W] x μ) :
    AEStronglyMeasurable[E] x μ := by
  have hr := h.intersect_real hV hF hW hH hE hEW hjoin hq hpos hx.re hxF.re hxW.re
  have hi := h.intersect_real hV hF hW hH hE hEW hjoin hq hpos hx.im hxF.im hxW.im
  apply ((Complex.continuous_ofReal.comp_aestronglyMeasurable hr).add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hi).mul_const Complex.I)).congr
  exact Eventually.of_forall fun ω => Complex.re_add_im (x ω)

end Reference
end UniqueCFT.Entropy.Planar
end
