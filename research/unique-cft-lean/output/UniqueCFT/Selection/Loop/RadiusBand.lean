module

public import UniqueCFT.Selection.Loop.RadiusLimit

/-! Uniform bounds for one smoothed error on the physical aperture
band pass to the centered joint probability. The angular variable
may carry additional randomness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Set Filter Real UniqueCFT.Geometry Loop
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {t : ℕ → ℝ} {E : ℝ → ℝ → ℝ} {G : ℕ × ℕ → ℝ}

theorem RadiusLimit.of_band (hm : Measurable (Function.uncurry E))
    (hg : Tendsto G iteratedTail (𝓝 0))
    (hu : ∀ᶠ ij in iteratedTail, ∀ β ∈ Icc (P.scale ij.1 / 4) (P.scale ij.1 / 3),
      Weighted P.α (fun y => |E (exp y) β|) (t ij.2) ∧
      smooth P.α (fun y => |E (exp y) β|) (t ij.2) ≤ G ij) :
    Q.RadiusLimit t E := by
  have := Q.probability
  have := timeMeasure.probability P.kernel
  let F := fun (ij : ℕ × ℕ) (s : ℝ) (u : Ω) => |E (exp (t ij.2+s)) (P.scale ij.1 * Q.β u)|
  have hh : ∀ᶠ ij in iteratedTail, Integrable (Function.uncurry (F ij))
      ((timeMeasure P.α).prod Q.μ) ∧
      (∫ z, Function.uncurry (F ij) z ∂(timeMeasure P.α).prod Q.μ) ≤ G ij := by
    filter_upwards [hu] with ij h
    have hf : Measurable (Function.uncurry (F ij)) :=
      continuous_abs.measurable.comp (hm.comp
        ((measurable_exp.comp (measurable_const.add measurable_fst)).prodMk
          (measurable_const.mul (Q.angle.sample.comp measurable_snd))))
    have hb : ∀ᵐ u ∂Q.μ, Integrable (fun s => F ij s u) (timeMeasure P.α) ∧
        (∫ s, F ij s u ∂timeMeasure P.α) ≤ G ij := by
      filter_upwards [Q.angle.band] with u hu
      have hp := (P.admissible ij.1).1.le
      have hx := h (P.scale ij.1 * Q.β u)
        ⟨by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hu.1 hp,
          by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hu.2 hp⟩
      refine ⟨(timeMeasure.integrable_iff P.kernel _).mpr hx.1, ?_⟩
      exact (timeMeasure.smooth P.kernel (fun y => |E (exp y) (P.scale ij.1 * Q.β u)|)
        (t ij.2)).trans_le hx.2
    have hi : Integrable (Function.uncurry (F ij)) ((timeMeasure P.α).prod Q.μ) := by
      apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      refine ⟨hb.mono fun _ h => h.1, ?_⟩
      apply (integrable_const (G ij)).mono'
        hf.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable
      filter_upwards [hb] with u hu
      simp only [Function.uncurry, Real.norm_eq_abs, F, abs_abs]
      rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact hu.2
    refine ⟨hi, ?_⟩
    rw [integral_prod_symm _ hi]
    exact (integral_mono_ae hi.integral_prod_right (integrable_const (G ij))
      (hb.mono fun _ h => h.2)).trans_eq (integral_const _ |>.trans (by simp))
  exact ⟨hh.mono fun _ h => h.1,
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      (hh.mono fun _ h => h.2) hg⟩

end UniqueCFT.Selection.AngularProbe
end
