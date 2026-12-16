module

public import UniqueCFT.Entropy.Loop.Clock
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Exact polar integration over a newly swept layer. At a fixed
radius the layer is just the time interval translated by the angular
aperture. The branch cut never meets the layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real MeasureTheory Set Filter

variable {a b d r ρ φ M : ℝ} {f : ℂ → ℝ}

theorem polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = orbit p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, orbit, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem measurable_orbit : Measurable (fun p : ℝ × ℝ => orbit p.1 p.2) :=
  (Complex.measurable_ofReal.comp measurable_fst).mul
    (Circle.measurable_coe.comp (Circle.exp.continuous.measurable.comp measurable_snd))

theorem measurable_tracePoint (d r : ℝ) :
    Measurable (fun q : ℝ × ℝ => tracePoint d r q.1 q.2) :=
  measurable_orbit.comp (measurable_snd.prodMk
    (measurable_fst.add ((measurable_aperture d r).comp measurable_snd)))

theorem Gap.arc_layer (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2))
    (hp : ρ ∈ radial d r) (hφ : φ ∈ Ioo (-π) π) :
    orbit ρ φ ∈ layer d r a b ↔ φ ∈ Ico (a + aperture d r ρ) (b + aperture d r ρ) := by
  rw [h.layer_iff ha hb, clock, orbit_norm (h.radius hp),
    arg_orbit (h.radius hp) (Ioo_subset_Ioc_self hφ), and_iff_right hp,
    mem_Ico, mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add]

theorem Gap.polar_slice (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2))
    (hab : a ≤ b) (hp : ρ ∈ radial d r) (f : ℂ → ℝ) :
    (∫ φ in Ioo (-π) π, ρ * (layer d r a b).indicator f (orbit ρ φ)) =
      ∫ θ in a..b, ρ * f (tracePoint d r θ ρ) := by
  let s := Ico (a + aperture d r ρ) (b + aperture d r ρ)
  have he : EqOn (fun φ => ρ * (layer d r a b).indicator f (orbit ρ φ))
      (s.indicator (fun φ => ρ * f (orbit ρ φ))) (Ioo (-π) π) := by
    intro φ hφ
    simp only [indicator, h.arc_layer ha hb hp hφ, s, mul_ite, mul_zero]
  have hs : s ⊆ Ioo (-π) π := by
    intro φ hφ
    have ht := h.aperture_bounds hp
    exact ⟨by linarith [ha.1, hφ.1, ht.1, pi_pos], by linarith [hb.2, hφ.2, ht.2]⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr hs, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (add_le_add_left hab (aperture d r ρ))]
  exact (intervalIntegral.integral_comp_add_right (fun φ => ρ * f (orbit ρ φ)) _).symm

/-- The change of variables is valid for any bounded measurable score. -/
theorem Gap.polar (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2))
    (hab : a ≤ b) (hf : Measurable f) (hm : ∀ z, |f z| ≤ M) :
    (∫ z in layer d r a b, f z) =
      ∫ ρ in radial d r, ∫ θ in a..b, ρ * f (tracePoint d r θ ρ) := by
  let g := (layer d r a b).indicator f
  let sector := Ioo (-π) π
  have hw := layer_window d r a b
  have hg := hf.indicator hw.measurable
  have he : (∫ z in layer d r a b, f z) =
      ∫ p in (Ioi (0 : ℝ)) ×ˢ sector, p.1 * g (orbit p.1 p.2) := by
    rw [← integral_indicator hw.measurable, ← Complex.integral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0:ℝ) ×ˢ sector from rfl]
    simp only [polar_eq, smul_eq_mul, g]
  rw [he, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (prod_mono (show radial d r ⊆ Ioi 0 from fun _ => h.radius) (Subset.refl sector))]
  · have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (orbit p.1 p.2)) (radial d r ×ˢ sector)
        ((volume : Measure ℝ).prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      have : IsFiniteMeasure (volume.restrict (radial d r)) := by unfold radial; infer_instance
      have : IsFiniteMeasure (volume.restrict sector) := by unfold sector; infer_instance
      apply Integrable.of_bound (measurable_fst.mul
        (hg.comp measurable_orbit)).aestronglyMeasurable ((d + r) * M)
      have hr : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (radial d r)).prod (volume.restrict sector),
          p.1 ∈ radial d r := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hr] with p hp
      change ‖p.1 * g (orbit p.1 p.2)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.radius hp)]
      have hx : |g (orbit p.1 p.2)| ≤ M := by
        unfold g
        by_cases hx : orbit p.1 p.2 ∈ layer d r a b
        · rw [indicator_of_mem hx]
          exact hm _
        rw [indicator_of_notMem hx, abs_zero]
        exact (abs_nonneg _).trans (hm 0)
      exact mul_le_mul hp.2.le hx (abs_nonneg _) ((h.radius hp).le.trans hp.2.le)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
    apply setIntegral_congr_fun measurableSet_Ioo
    exact fun _ hp => h.polar_slice ha hb hab hp f
  · rintro ⟨ρ, φ⟩ ⟨⟨hp, hφ⟩, hn⟩
    have hx : orbit ρ φ ∉ layer d r a b := by
      intro hz
      have ht := ((h.layer_iff ha hb).mp hz).1
      rw [orbit_norm hp] at ht
      exact hn ⟨ht, hφ⟩
    exact mul_eq_zero_of_right ρ (indicator_of_notMem hx _)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
