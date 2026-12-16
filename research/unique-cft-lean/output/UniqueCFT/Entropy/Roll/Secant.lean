module

public import UniqueCFT.Entropy.Roll.Payment
public import UniqueCFT.Entropy.Inner.Saturation.Dyadic

/-! The angular loss at length v is controlled by the secant at 2v.
This estimate uses only one masked arm and its own initial slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Saturation
open Real MeasureTheory Set Filter

variable {S : Finset Site → ℝ} {M v r ε : ℝ} {w : ℝ → ℝ}

theorem angle_mono (h : StripEntropy S M) (hm : Mask (angleMask w) ε) (hr : 0 < r) :
    MonotoneOn (angleMean S r w) (Ici 0) := by
  intro a ha b hb hab
  apply integral_mono_ae (integrable_charge h.site hm _ _) (integrable_charge h.site hm _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_le_mul_of_nonneg_left (capCharge_mono h.submod h.site hr hθ ha hb hab)
    (hm.nonneg 1 _)

theorem angle_secant (h : StripEntropy S M) (hm : Mask (angleMask w) ε)
    (hr : 0 < r) (hv : 0 < v) :
    angleMean S r w v ≤ 2 * (armSlope (relativeContact S r (angleMask w r)) -
      armSecant (relativeContact S r (angleMask w r)) (2*v)) := by
  have hv' := mul_pos two_pos hv
  have hi : IntegrableOn (angleMean S r w) (Ico 0 (2*v)) :=
    Integrable.of_bound (measurable_angleMean S hm r).aestronglyMeasurable
      (π * (r^2 * (2*M))) (.of_forall fun _ =>
        by rw [Real.norm_eq_abs]; exact angleMean_abs_le h.site hm _ _)
  have hu : Ico v (2*v) ⊆ Ico (0:ℝ) (2*v) := Ico_subset_Ico hv.le le_rfl
  have he : (∫ _ in Ico v (2*v), angleMean S r w v) ≤
      ∫ x in Ico 0 (2*v), angleMean S r w x := by
    refine le_trans ?_ (setIntegral_mono_set hi ?_ (.of_forall fun _ hz => hu hz))
    · apply integral_mono_ae (integrable_const _) (hi.mono_set hu)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact angle_mono h hm hr hv.le (hv.le.trans hx.1) hx.1
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact angle_nonneg h hm hx.1 hr
  rw [setIntegral_const, volume_real_Ico, max_eq_left (by linarith : 0 ≤ 2*v-v),
    smul_eq_mul] at he
  rw [armSlope_angle h hr hm, armSecant, armLimit_angle h hr hm hv'.le,
    integral_sub (integrable_const _) hi, setIntegral_const, volume_real_Ico, sub_zero,
    max_eq_left hv'.le, smul_eq_mul]
  field_simp
  linarith only [he]

theorem bill_log (S : Finset Site → ℝ) (w : ℝ → ℝ) (v t : ℝ) {A B : ℝ} (ha : A ≤ B) :
    bill S w v (exp (t+A)) (exp (t+B)) =
      ∫ u in Ioc A B, angleMean S (exp (t+u)) w v := by
  have hi := add_le_add_right ha t
  have hd : ∀ u ∈ Ioo (min (t+A) (t+B)) (max (t+A) (t+B)), HasDerivAt exp (exp u) u :=
    fun _ _ => hasDerivAt_exp _
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun ρ => angleMean S ρ w v / ρ) continuous_exp.continuousOn hd
    (fun u _ => (exp_pos u).le)
  simp only [Function.comp_apply, div_mul_cancel₀ _ (exp_pos _).ne'] at he
  rw [bill, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (exp_le_exp.mpr hi), ← he,
    ← intervalIntegral.integral_of_le ha]
  exact (intervalIntegral.integral_comp_add_left (fun u => angleMean S (exp u) w v) t).symm

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
