module

public import UniqueCFT.Field.Spectrum.Continuation

/-! Products of Schwartz frequency tests act by operator composition.
A single positive-axis exponential multiplier realizes imaginary-time
translation, independently of any extension to negative frequencies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open MeasureTheory Filter FourierTransform
open scoped Topology InnerProductSpace Real FourierTransform SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E)

def multiplierProduct (f g : TestLine) : TestLine :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

theorem multiplierProduct_apply (f g : TestLine) (p : ℝ) :
    multiplierProduct f g p = f p * g p := rfl

private def evalInverse (p : ℝ) : TestLine →L[ℂ] ℂ :=
  ((BoundedContinuousFunction.evalCLM ℂ p).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)).comp (fourierInvCLM ℂ TestLine)

private theorem evalInverse_apply (p : ℝ) (f : TestLine) :
    evalInverse p f = 𝓕⁻ f p := rfl

private theorem multiplierProduct_test (f g : TestLine) (w : TestLine →L[ℂ] ℂ) :
    w (𝓕 (multiplierProduct f g)) =
      ∫ t : ℝ, 𝓕 f t * w (SchwartzMap.compSubConstCLM ℂ t (𝓕 g)) := by
  obtain ⟨v,hv⟩ := exists_smear (1 : ℝ) (𝓕 f) (𝓕 g)
  have he : 𝓕⁻ v = multiplierProduct f g := by
    apply SchwartzMap.ext
    intro r
    rw [← evalInverse_apply, hv, multiplierProduct_apply]
    conv_rhs =>
      lhs
      rw [← fourierInv_fourier_eq (F := TestLine) f,
        SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [evalInverse_apply, smul_eq_mul, mul_one, fourierInv_shift, Real.inner_apply,
      fourierInv_fourier_eq]
    ring
  rw [← he, fourier_fourierInv_eq, hv]
  simp

theorem packet_product (f g : TestLine) (y : E) :
    packet U (multiplierProduct f g) y = packet U f (packet U g y) := by
  apply ext_inner_left ℂ
  intro x
  change coefficient U x y (𝓕 (multiplierProduct f g)) = _
  rw [inner_packet, multiplierProduct_test]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  apply congrArg (_ * ·)
  rw [coefficient_apply, ← ContinuousLinearMap.adjoint_inner_left, inner_packet]
  conv_lhs => rw [← integral_add_right_eq_self _ t]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_left,
    ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.comp_apply, ← U.add, add_comm]

variable {U}

theorem packet_phase (hU : PositiveSpectrum U) {z : ℂ} (hz : 0 ≤ z.im) (f : TestLine)
    (hf : ∀ p : ℝ, 0 ≤ p → f p = phase z p) (x : E) :
    continuation hU z x = packet U f x := by
  refine tendsto_nhds_unique (regularized_tendsto hU x hz) ?_
  refine (((packet U f).continuous.tendsto x).comp (packet_tendsto U x)).congr fun n => ?_
  rw [Function.comp_apply, ← packet_product, regularized]
  have he : packet U (multiplierProduct f (cutoff n)) =
      packet U (twist (cutoff n) (compact_cutoff n) z) := by
    apply packet_congr hU
    intro p hp
    rw [multiplierProduct_apply, twist_apply, hf p hp]
  rw [he]

end UniqueCFT.GNS.Spectrum
end
