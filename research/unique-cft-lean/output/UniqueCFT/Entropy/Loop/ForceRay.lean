module

public import UniqueCFT.Entropy.Loop.ForceHalf
import Mathlib.Tactic.Linarith

/-! The single-step ray moment has compact support at every finite
window. There is no tail assumption on the infinite-volume reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Step

open Set MeasureTheory Filter TwoSided

variable {S : Finset Site → ℝ} {M d x : ℝ}

theorem ray_measurable (S : Finset Site → ℝ) (n : ℕ) (d : ℝ) :
    Measurable (ray S n d) :=
  measurable_sample S n (D := fun _ : ℝ => region d)
    (measurable_snd (measurable_region d)) Complex.measurable_ofReal.neg

theorem contained (hd : 0 ≤ d) (x : ℝ) (a : Circle) :
    condition (region d) (-(x : ℂ)) a ⊆ condition flat 0 a := by
  intro i hi
  change (0 + rotation a (embed i)).im < 0
  have ht : (-(x : ℂ) + rotation a (embed i)).im < 0 :=
    hi.elim (fun h => h.trans_le (neg_nonpos.mpr hd)) (fun h => h.2)
  simpa using ht

theorem ray_nonneg (hs : Submodular S) (hb : SiteBound S M) (n : ℕ)
    (hd : 0 ≤ d) (x : ℝ) : 0 ≤ ray S n d x := by
  rw [← sample_flat hb n]
  exact integral_mono (integrable_value hb n measurable_flat 0)
    (integrable_value hb n (measurable_region d) (-(x : ℂ)))
    fun p => read_antitone hs (contained hd x p.2) _

theorem ray_zero (hb : SiteBound S M) (n : ℕ) (hd : 0 ≤ d)
    (hx : 2 * (n : ℝ) < x) : ray S n d x = 0 := by
  rw [← sample_flat hb n]
  apply integral_congr_ae
  have hm : ∀ᵐ p ∂frameLaw, ‖p.1‖ < 1 :=
    Measure.quasiMeasurePreserving_fst.ae centerLaw_mem
  filter_upwards [hm] with p hp
  apply read_congr
  intro i hi _
  refine ⟨fun h => contained hd x p.2 h, fun h => Or.inr ⟨?_, ?_⟩⟩
  · have hi' := circleWindow_radius hp hi
    have hu := (Complex.re_le_norm (rotation p.2 (embed i))).trans
      ((LinearIsometryEquiv.norm_map _ _).le.trans hi')
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    linarith only [hu,hx]
  · change (0 + rotation p.2 (embed i)).im < 0 at h
    simpa using h

theorem ray_integrable (hb : SiteBound S M) (n : ℕ) (hd : 0 ≤ d) :
    IntegrableOn (fun x => x * ray S n d x) (Ioi 0) := by
  let f := fun x => x * ray S n d x
  have hi : IntegrableOn f (Ioc 0 (2 * (n : ℝ))) := by
    apply Integrable.of_bound (measurable_id'.mul (ray_measurable S n d)).aestronglyMeasurable
      (2 * (n : ℝ) * M)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
    exact mul_le_mul hx.2 (sample_bound hb n _ _) (abs_nonneg _) (by positivity)
  have hu : IntegrableOn f (Ioi (2 * (n : ℝ))) := by
    apply (integrable_zero _ _ _).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.zero_apply, f, ray_zero hb n hd hx, mul_zero]
  exact (hi.union hu).mono_set (fun x hx => by
    rcases le_or_gt x (2 * (n : ℝ)) with h | h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr h)

theorem moment_order (hs : Submodular S) (hb : SiteBound S M) (n : ℕ) :
    MonotoneOn (moment S n) (Ici 0) := by
  intro d hd e he h
  exact moment_mono hs hb n h (ray_integrable hb n hd) (ray_integrable hb n he)

theorem moment_nonneg (hs : Submodular S) (hb : SiteBound S M) (n : ℕ) (hd : 0 ≤ d) :
    0 ≤ moment S n d :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
    mul_nonneg (le_of_lt hx) (ray_nonneg hs hb n hd x))

end UniqueCFT.Entropy.Sweep.Step
end
