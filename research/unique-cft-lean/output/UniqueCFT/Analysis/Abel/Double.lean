module

public import UniqueCFT.Analysis.Abel.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

/-! Finite Abel inversion by an absolutely convergent double integral.
No global integrability or regularity of the signal is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Filter Real Set

variable {S : ℝ} {F G : ℝ → ℝ}

/-- On a bounded interval a finite weighted norm controls the unweighted
norm, since the reciprocal of the endpoint weight is bounded. -/
theorem drop_endpoint_weight
    (h : IntegrableOn (fun v => F v * kernel (S - v)) (Ioo 0 S)) :
    IntegrableOn F (Ioo 0 S) := by
  have hm : AEStronglyMeasurable (fun v => √(S - v)) (volume.restrict (Ioo 0 S)) :=
    (continuous_const.sub continuous_id').sqrt.aestronglyMeasurable
  have hb : ∀ᵐ v ∂volume.restrict (Ioo 0 S), ‖√(S - v)‖ ≤ √S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_sqrt (sub_le_self _ hv.1.le)
  unfold IntegrableOn at h ⊢
  apply (h.mul_bdd hm hb).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact inv_mul_cancel_right₀ (sqrt_pos.mpr (sub_pos.mpr hv.2)).ne' (F v)

private theorem pair_integral {v : ℝ} (hv : v ∈ Ioo 0 S) :
    (∫ s in Ioo 0 S, kernel (s - v) * kernel (S - s)) = π := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (kernel_convolution hv.2).2
  · intro s hs
    by_cases h : s ≤ v
    · rw [kernel_zero (sub_nonpos.mpr h), zero_mul]
    · have he : S ≤ s := le_of_not_gt (fun h' => hs ⟨hv.1.trans (not_le.mp h), h'⟩)
      rw [kernel_zero (sub_nonpos.mpr he), mul_zero]

/-- The integrable majorant comes from convolving the two endpoint kernels
at fixed v. This justifies reversing the order for signed signals. -/
theorem double_integrable (hF : IntegrableOn F (Ioo 0 S)) :
    Integrable (fun p : ℝ × ℝ => F p.1 * (kernel (p.2 - p.1) * kernel (S - p.2)))
      ((volume.restrict (Ioo 0 S)).prod (volume.restrict (Ioo 0 S))) := by
  have hm : Measurable (fun p : ℝ × ℝ => kernel (p.2 - p.1) * kernel (S - p.2)) := by
    fun_prop
  refine (integrable_prod_iff (hF.aestronglyMeasurable.comp_fst.mul
    hm.aestronglyMeasurable)).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact ((kernel_convolution hv.2).1.integrableOn).const_mul (F v)
  · apply (hF.norm.mul_const π).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (kernel_nonneg _), integral_const_mul,
      pair_integral hv]

/-- Applying the unnormalized Abel transform twice gives π times the
ordinary primitive. The second integral is also absolutely convergent. -/
theorem double_abel (hF : IntegrableOn F (Ioo 0 S))
    (hG : ∀ s ∈ Ioo 0 S, (∫ v in Ioo 0 s, F v * kernel (s - v)) = G s) :
    IntegrableOn (fun s => G s * kernel (S - s)) (Ioo 0 S) ∧
    (∫ s in Ioo 0 S, G s * kernel (S - s)) = (∫ v in Ioo 0 S, F v) * π := by
  let H (v s : ℝ) := F v * (kernel (s - v) * kernel (S - s))
  let m := volume.restrict (Ioo 0 S)
  have hi : Integrable (Function.uncurry H) (m.prod m) := double_integrable hF
  have he : (fun s => ∫ v, H v s ∂m) =ᵐ[m] (fun s => G s * kernel (S - s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [H, m, ← mul_assoc, integral_mul_const]
    rw [← hG s hs]
    congr 1
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo le_rfl hs.2.le)
    intro v hv
    have hv' : s ≤ v := le_of_not_gt (fun h => hv.2 ⟨hv.1.1, h⟩)
    rw [kernel_zero (sub_nonpos.mpr hv'), mul_zero]
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_integral_swap hi, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  simp only [H, m, integral_const_mul, pair_integral hv]

end UniqueCFT.Abel
end
