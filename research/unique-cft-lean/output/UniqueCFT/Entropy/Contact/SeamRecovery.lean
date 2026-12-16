module

public import UniqueCFT.Entropy.Contact.SeamLocal
public import UniqueCFT.Entropy.Contact.SeamUpdate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Recover the exterior intersection from a bounded reference window.
Testing the corrected vector after multiplication by exterior events
avoids any continuity assumption about germs of unbounded regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α ι : Type*} {m V F H : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {q x : α → ℝ}

theorem RecordBound.mul_memLp (hq : RecordBound μ m₀ q) (hx : MemLp x 2 μ) :
    MemLp (x * q) 2 μ := by
  obtain ⟨K, hK⟩ := hq.bound
  refine hx.of_le_mul (c := K) (hx.aestronglyMeasurable.mul hq.measurable) ?_
  filter_upwards [hK] with ω hω
  rw [Pi.mul_apply, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

namespace Correction

variable [IsFiniteMeasure μ] [Fact (m ≤ m₀)] {E : ι → MeasurableSpace α}
    (h : Correction m F μ q) (hV : V ≤ m) (hH : H ≤ F) (hHV : H ≤ V)
    (hj : JointEvents μ m F V) (he : ∀ i, F ≤ E i)
    (ht : ∀ f : α → ℝ, MemLp f 2 μ → (∀ i, AEStronglyMeasurable[E i] f μ) →
      AEStronglyMeasurable[H] (μ[f * q | V]) μ)

include h hV hH hHV hj he ht

theorem recover_real (hx : MemLp x 2 μ) (hm : AEStronglyMeasurable[m] x μ)
    (hs : ∀ i, AEStronglyMeasurable[E i] x μ) :
    AEStronglyMeasurable[F] x μ := by
  have h₀ : m ≤ m₀ := Fact.out
  have hF := h.sub.trans h₀
  have hV₀ := hV.trans h₀
  have hq := h.record.mono h₀
  let y := μ[x * q | F]
  have hy : MemLp y 2 μ := (hq.mul_memLp hx).condExp (by norm_num)
  have hym : AEStronglyMeasurable[F] y μ := stronglyMeasurable_condExp.aestronglyMeasurable
  have hi := hq.mul_integrable (hx.integrable (by norm_num))
  have hi' : Integrable (y * q) μ := hq.mul_integrable (hy.integrable (by norm_num))
  have hz : μ[(x - y) * q | F] =ᵐ[μ] 0 := by
    rw [sub_mul]
    refine (condExp_sub hi hi' F).trans ?_
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left hym hi' (hq.integrable le_rfl),
      h.normalized] with ω hω hn
    change y ω - μ[y * q | F] ω = 0
    rw [hω, Pi.mul_apply, hn, mul_one, sub_self]
  have hw : Integrable ((x - y) * q) μ :=
    hq.mul_integrable ((hx.sub hy).integrable (by norm_num))
  have hu : (x - y) * q =ᵐ[μ] 0 := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' h₀
      (fun _ _ _ => hw.integrableOn) (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
      ((hm.sub (hym.mono h.sub)).mul h.measurable) aestronglyMeasurable_zero
    intro a ha _
    refine hj.integral_eq hF hV₀ hw (integrable_zero _ _ _) ?_ a ha
    intro s t hs' ht'
    have hem : AEStronglyMeasurable[H] (μ[s.indicator (x - y) * q | V]) μ := by
      apply ht _ ((hx.sub hy).indicator (hF s hs').nullMeasurableSet)
      intro i
      have heq : s.indicator (x - y) = s.indicator (fun _ => (1 : ℝ)) * (x - y) := by
        funext ω
        by_cases hω : ω ∈ s <;> simp [hω]
      rw [heq]
      exact (RecordBound.indicator_one (μ := μ) (he i _ hs')).measurable.mul
        ((hs i).sub (hym.mono (he i)))
    have heq : s.indicator (x - y) * q = s.indicator ((x - y) * q) := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [heq] at hem
    have he₁ : μ[s.indicator ((x - y) * q) | H] =ᵐ[μ] 0 := by
      have h₁ : μ[s.indicator ((x - y) * q) | F] =ᵐ[μ] 0 := by
        refine (condExp_indicator hw hs').trans ?_
        filter_upwards [hz] with ω hω
        by_cases ht : ω ∈ s <;> simp [ht, hω]
      refine (condExp_condExp_of_le hH hF).symm.trans ((condExp_congr_ae h₁).trans ?_)
      rw [condExp_zero]
    have he₂ : μ[s.indicator ((x - y) * q) | V] =ᵐ[μ] 0 :=
      (condExp_of_aestronglyMeasurable' (hH.trans hF) hem integrable_condExp).symm.trans
        ((condExp_condExp_of_le hHV hV₀).trans he₁)
    rw [inter_comm, ← setIntegral_indicator (hF _ hs'),
      ← setIntegral_condExp hV₀ (hw.indicator (hF _ hs')) ht']
    simp only [Pi.zero_apply, integral_zero]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae he₂)
  apply hym.congr
  filter_upwards [hu, h.positive] with ω hω hp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hω).resolve_right hp.ne')).symm

theorem recover : ExteriorMeet m F μ E := by
  intro v hv
  have hv' := lpMeas.aestronglyMeasurable v
  have hr := h.recover_real hV hH hHV hj he ht (Lp.memLp v.val).re hv'.re (fun i => (hv i).re)
  have hi := h.recover_real hV hH hHV hj he ht (Lp.memLp v.val).im hv'.im (fun i => (hv i).im)
  apply ((Complex.continuous_ofReal.comp_aestronglyMeasurable hr).add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hi).mul_const Complex.I)).congr
  exact Eventually.of_forall fun ω => Complex.re_add_im (v.val ω)

end Correction
end UniqueCFT.Entropy.Planar
end
