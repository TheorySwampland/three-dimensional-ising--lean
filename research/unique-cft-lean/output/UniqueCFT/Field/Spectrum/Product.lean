module

public import UniqueCFT.Field.Spectrum.Fourier
public import UniqueCFT.Field.Spectrum.Packet

/-! The time Fourier representation sends products of multipliers to
operator products. In particular a packet with multiplier |f|² is positive. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open MeasureTheory FourierTransform Filter
open scoped FourierTransform SchwartzMap InnerProductSpace ComplexConjugate Topology Real

abbrev TestLine := 𝓢(ℝ, ℂ)

def squareAmp (f : TestLine) : TestLine :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f) f

theorem squareAmp_apply (f : TestLine) (s : ℝ) :
    squareAmp f s = conj (f s) * f s := rfl

private def inverseEval (p : ℝ) : TestLine →L[ℂ] ℂ :=
  ((BoundedContinuousFunction.evalCLM ℂ p).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)).comp (fourierInvCLM ℂ TestLine)

private theorem inverseEval_apply (p : ℝ) (f : TestLine) :
    inverseEval p f = 𝓕⁻ f p := rfl

private theorem real_eval (f : TestLine) (r : ℝ) :
    f r = ∫ t : ℝ, Complex.exp ((2 * π * (t*r) : ℝ) * Complex.I) * 𝓕 f t := by
  conv_lhs => rw [← fourierInv_fourier_eq (F := TestLine) f,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [Real.inner_apply, smul_eq_mul]

private theorem packet_square_test (f : TestLine) (w : TestLine →L[ℂ] ℂ) :
    w (𝓕 (squareAmp f)) = ∫ t : ℝ, 𝓕 f t *
      w (SchwartzMap.compSubConstCLM ℂ t
        (𝓕 (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f))) := by
  let g := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f
  obtain ⟨v,hv⟩ := exists_smear (1 : ℝ) (𝓕 f) (𝓕 g)
  have he : 𝓕⁻ v = squareAmp f := by
    ext r
    rw [← inverseEval_apply, hv, squareAmp_apply]
    conv_rhs => rhs; rw [real_eval f r]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [inverseEval_apply, smul_eq_mul, mul_one, fourierInv_shift, Real.inner_apply,
      fourierInv_fourier_eq]
    change 𝓕 f t * (_ * conj (f r)) = _
    ring
  rw [← he, fourier_fourierInv_eq, hv]
  simp [g]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (U : OneParameterUnitaryGroup E)

/-- The tempered matrix coefficient of a strongly continuous unitary group. -/
def coefficient (x y : E) : TestLine →L[ℂ] ℂ := by
  let L : TestLine →ₗ[ℂ] ℂ :=
    { toFun := fun f => ⟪x, timeIntegral U f y⟫_ℂ
      map_add' := fun f g => by
        simp only [timeIntegral_apply, add_apply, add_smul, integral_add
          (integrable_group U f y) (integrable_group U g y), inner_add_right]
      map_smul' := fun c f => by
        simp only [timeIntegral_apply, smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_smul, integral_smul, inner_smul_right] }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  let P : TestLine →L[ℂ] Lp ℂ 1 (volume : Measure ℝ) := SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure ℝ)
  have hp : Tendsto (fun f => ‖x‖ * (‖P f‖ * ‖y‖)) (𝓝 0) (𝓝 0) := by
    have hP : Tendsto (fun f => ‖P f‖) (𝓝 0) (𝓝 0) := by
      simpa using (P.continuous.tendsto 0).norm
    simpa using (hP.mul_const ‖y‖).const_mul ‖x‖
  refine squeeze_zero_norm (a := fun f => ‖x‖ * (‖P f‖ * ‖y‖)) (fun f => ?_) hp
  refine (norm_inner_le_norm x (timeIntegral U f y)).trans ?_
  change ‖x‖ * ‖∫ t : ℝ, f t • U.U t y‖ ≤ ‖x‖ * (‖f.toLp 1 volume‖ * ‖y‖)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, norm_group, integral_mul_const, SchwartzMap.norm_toLp_one]

theorem coefficient_apply (x y : E) (f : TestLine) :
    coefficient U x y f = ∫ t : ℝ, f t * ⟪x, U.U t y⟫_ℂ := by
  change ⟪x,timeIntegral U f y⟫_ℂ = _
  rw [timeIntegral_apply, ← integral_inner (integrable_group U f y)]
  simp only [inner_smul_right]

private theorem fourier_conjugate (f : TestLine) (r : ℝ) :
    𝓕 (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f) r =
      conj (𝓕 f (-r)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.fourier_coe,
    Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]
  rfl

theorem inner_packet_square (f : TestLine) (x y : E) :
    ⟪packet U f x, packet U f y⟫_ℂ = ⟪x,packet U (squareAmp f) y⟫_ℂ := by
  change _ = coefficient U x y (𝓕 (squareAmp f))
  rw [inner_packet, packet_square_test]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  apply congrArg (_ * ·)
  rw [coefficient_apply, ← integral_sub_left_eq_self _ volume t, packet_apply,
    ← inner_conj_symm, ← integral_inner (integrable_group U _ _), ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [inner_smul_right, map_mul, inner_conj_symm, SchwartzMap.compSubConstCLM_apply,
    fourier_conjugate, sub_right_comm, sub_self, zero_sub, neg_neg]
  rw [← inner_group U s x (U.U (t - s) y), ← ContinuousLinearMap.comp_apply,
    ← U.add, add_sub_cancel]

end UniqueCFT.GNS.Spectrum
end
