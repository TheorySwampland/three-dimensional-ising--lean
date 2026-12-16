module

public import UniqueCFT.Entropy.Roll.Entry
public import UniqueCFT.Entropy.Roll.Angular

/-! The fixed-radius circular sweep with an arbitrary bounded Borel
score. An angular cutoff can be imposed before integrating over the
entry clock. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Set MeasureTheory Filter Real

variable {d r s t θ β M : ℝ} {f : ℂ → ℝ}

def radialPrice (f : ℂ → ℝ) (d r θ : ℝ) :=
  ∫ ρ in radial d r, ρ * f (tracePoint d r θ ρ)

theorem polar_swap (g : Gap d r) (hs : s ∈ Icc 0 (π/2)) (ht : t ∈ Icc 0 (π/2))
    (hst : s ≤ t) (hf : Measurable f) (hm : ∀ z, |f z| ≤ M) :
    IntegrableOn (radialPrice f d r) (Ico s t) ∧
    (∫ z in layer d r s t, f z) = ∫ θ in Ico s t, radialPrice f d r θ := by
  have hi : Integrable (fun p : ℝ × ℝ => p.2 * f (tracePoint d r p.1 p.2))
      ((volume.restrict (Ioc s t)).prod (volume.restrict (radial d r))) := by
    have : IsFiniteMeasure (volume.restrict (radial d r)) := by unfold radial; infer_instance
    apply Integrable.of_bound (measurable_snd.mul
      (hf.comp (measurable_tracePoint d r))).aestronglyMeasurable ((d + r) * M)
    have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc s t)).prod (volume.restrict (radial d r)),
        p.2 ∈ radial d r := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hp] with p hz
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos (g.radius hz)]
    exact mul_le_mul hz.2.le (hm _) (abs_nonneg _) ((g.radius hz).le.trans hz.2.le)
  rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    g.polar hs ht hst hf hm]
  refine ⟨hi.integral_prod_left, ?_⟩
  simp only [radialPrice, intervalIntegral.integral_of_le hst]
  exact (integral_integral_swap
    (f := fun θ ρ => ρ * f (tracePoint d r θ ρ)) hi).symm

theorem radialPrice_eq (g : Gap d r) (f : ℂ → ℝ) (θ : ℝ) :
    radialPrice f d r θ =
      d*r * ∫ φ in Ioc (0:ℝ) π, sin φ * f (tracePoint d r θ (capRadius d r (π-φ))) := by
  have he := g.radial_integral (fun ρ => f (tracePoint d r θ ρ))
  have hf := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
    (fun φ => sin φ * f (tracePoint d r θ (capRadius d r φ))) π
  simp only [sin_pi_sub, sub_self, sub_zero, intervalIntegral.integral_of_le pi_pos.le] at hf
  rw [intervalIntegral.integral_of_le pi_pos.le] at he
  exact he.trans (congrArg ((d*r) * ·) hf.symm)

theorem sin_score_integrable (hf : Measurable f) (hm : ∀ z, |f z| ≤ M) (d r θ : ℝ) :
    IntegrableOn (fun φ => sin φ * f (tracePoint d r θ (capRadius d r (π-φ)))) (Ioc 0 π) := by
  have hc : Continuous (capRadius d r) := by unfold capRadius; fun_prop
  have hx := (hf.comp (measurable_tracePoint d r)).comp
    ((measurable_const (a := θ)).prodMk (hc.measurable.comp
      ((measurable_const (a := π)).sub measurable_id')))
  apply Integrable.of_bound (measurable_sin.mul hx).aestronglyMeasurable M
  filter_upwards with φ
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (hm _)

theorem polar_le (g : Gap d r) (hs : s ∈ Icc 0 (π/2)) (ht : t ∈ Icc 0 (π/2))
    (hst : s ≤ t) (hf : Measurable f) (hm : ∀ z, |f z| ≤ M) (hb : 0 ≤ β)
    {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc 0 π))
    (hu : ∀ θ ∈ Ico s t, ∀ φ ∈ Ioc 0 π, sin φ * f (tracePoint d r θ (capRadius d r (π-φ))) ≤
      (Ioc (β/2) (π-β/2)).indicator q φ) :
    (∫ z in layer d r s t, f z) ≤ (t-s) * (d*r * ∫ φ in Ioc (β/2) (π-β/2), q φ) := by
  obtain ⟨hi, he⟩ := polar_swap g hs ht hst hf hm
  have hc : Ioc (β/2) (π-β/2) ⊆ Ioc 0 π := Ioc_subset_Ioc (by linarith) (by linarith)
  rw [he, ← max_eq_left (sub_nonneg.mpr hst), ← Real.volume_real_Ico,
    ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae hi (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
  rw [radialPrice_eq g]
  apply mul_le_mul_of_nonneg_left _ (mul_pos g.large g.pos).le
  rw [← inter_eq_right.mpr hc, ← setIntegral_indicator measurableSet_Ioc]
  apply integral_mono_ae (sin_score_integrable hf hm d r θ) (hq.indicator measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
  exact hu θ hθ φ hφ

end UniqueCFT.Entropy.Sweep.Roll
end
