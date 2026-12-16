module

public import UniqueCFT.Field.Spectrum.FlatShift

/-! The OS II multiplier for a positive time gap equals a Schwartz
packet of real-time translations. We compare on the common momentum
cone, so the choice of cutoff at negative frequencies is irrelevant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Filter MeasureTheory FourierTransform
open QFTInfra.Foundation
open scoped SchwartzMap FourierTransform Real

variable {d n m : ℕ} [NeZero d]

private def flatEval {k : ℕ} (ξ : Fin k → ℝ) : 𝓢(Fin k → ℝ, ℂ) →L[ℂ] ℂ :=
  ((BoundedContinuousFunction.evalCLM ℂ ξ).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Fin k → ℝ) ℂ)).comp physicsFourierFlatCLM

private theorem flatEval_apply {k : ℕ} (ξ : Fin k → ℝ) (f : 𝓢(Fin k → ℝ, ℂ)) :
    flatEval ξ f = physicsFourierFlatCLM f ξ := rfl

private theorem eval_phase (f : TestLine) (p : ℝ) :
    f p = ∫ t : ℝ, phase t p * 𝓕 f t := by
  conv_lhs =>
    rw [← fourierInv_fourier_eq (F := TestLine) f, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.inner_apply, smul_eq_mul, phase, frequency]
  congr 2
  push_cast
  ring

abbrev Flat (d n m : ℕ) := Fin ((n + (m+1)) * (d+1)) → ℝ

theorem packet_fourier (d n m : ℕ) [NeZero d] (f : TestLine) (F : 𝓢(Flat d n m, ℂ)) :
    ∃ v : 𝓢(Flat d n m, ℂ),
      (∀ ξ, physicsFourierFlatCLM v ξ = f (section43SuccRightEtaCLM d n m ξ) *
        physicsFourierFlatCLM F ξ) ∧
      ∀ L : 𝓢(Flat d n m, ℂ) →L[ℂ] ℂ, L v =
        ∫ r : ℝ, 𝓕 f r * L (SCV.translateSchwartz
          (r • section43SuccRightTimeShiftFlatDirection d n m) F) := by
  let a := section43SuccRightTimeShiftFlatDirection d n m
  obtain ⟨v,hv⟩ := exists_smear (-a) (𝓕 f) F
  have hs (r : ℝ) : SchwartzMap.compSubConstCLM ℂ (r • -a) F =
      SCV.translateSchwartz (r • a) F := by
    apply SchwartzMap.ext
    intro ξ
    rw [SchwartzMap.compSubConstCLM_apply, smul_neg, sub_neg_eq_add, SCV.translateSchwartz_apply]
  simp_rw [hs] at hv
  refine ⟨v,fun ξ => ?_,hv⟩
  rw [← flatEval_apply, hv, eval_phase, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [flatEval_apply, section43_physicsFourierFlatCLM_translateSchwartz_apply]
  unfold a
  rw [phase_shift]
  ring

theorem flat_time_packet (φ : Test d n) (ψ : Test d (m+1)) {t : ℝ} (ht : 0 < t)
    (L : 𝓢(Flat d n m, ℂ) →L[ℂ] ℂ)
    (hL : HasFourierSupportIn (section43WightmanSpectralRegion d (n + (m+1))) L) :
    L (section43OS24Kernel_succRight d n m φ ψ t ht) =
      ∫ r : ℝ, 𝓕 (section43PsiZTimeTest t ht) r *
        L (physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := d)
          (φ.conjTensorProduct (timeShiftSchwartzNPoint (d := d) r ψ)))) := by
  let F := OSReconstruction.flattenSchwartzNPoint (d := d) (φ.conjTensorProduct ψ)
  obtain ⟨v,hv,hw⟩ := packet_fourier d n m (section43PsiZTimeTest t ht) F
  have he : L (section43OS24Kernel_succRight d n m φ ψ t ht) =
      L (physicsFourierFlatCLM v) := by
    refine hasFourierSupportIn_eqOn hL (fun ξ hξ => ?_)
    rw [section43OS24Kernel_succRight_apply_of_mem_spectralRegion d n m φ ψ ht ξ hξ, hv]
    unfold F
    rw [physicsFourierFlatCLM_flatten_conjTensorProduct_eq_frequencyRepresentatives_on_spectralRegion
      d n m φ ψ hξ]
    rfl
  rw [he, ← ContinuousLinearMap.comp_apply, hw]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [flatten_tensor_shift, F, ContinuousLinearMap.comp_apply]

end UniqueCFT.GNS.Spectrum.Wick
end
