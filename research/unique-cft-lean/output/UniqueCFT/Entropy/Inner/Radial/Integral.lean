module

public import UniqueCFT.Entropy.Inner.Radial.Angular
public import UniqueCFT.Entropy.Inner.Polygon.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the folded arc and the profile bound on a common angular
interval. The finite-arm profile may be compared with any symmetric
drop satisfying the pointwise short-arm estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set MeasureTheory UniqueCFT.Geometry.Polygon

variable {n : ℕ} {r p v M : ℝ} {S : Finset Site → ℝ} {f : ℝ → ℝ}

theorem integrable_radialWeight (n : ℕ) {a : ℝ} (hi : IntegrableOn f (Ioo 0 a)) :
    IntegrableOn (fun θ => radialWeight n θ * f θ) (Ioo 0 a) := by
  have hs := hi.bdd_mul (f := sin) (c := 1) continuous_sin.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_sin_le_one x)
  have hc := hi.bdd_mul (f := cos) (c := 1) continuous_cos.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one x)
  simpa only [IntegrableOn, radialWeight, sub_mul, one_mul, mul_assoc] using
    (hs.const_mul (tan (turn n / 2))).sub' (hi.sub' hc)

private theorem double_arc {a : ℝ} (ha : 0 < a) (hi : IntegrableOn f (Ioo 0 a))
    (he : ∀ θ, f (a-θ) = f θ) :
    (∫ θ in Ioo 0 a, f θ) = 2 * ∫ θ in Ioo 0 (a/2), f θ := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hi
  change IntegrableOn f (Ioc 0 a) at hi
  have hl : IntervalIntegrable f volume 0 (a/2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos ha).le).mpr
      (hi.mono_set (Ioc_subset_Ioc_right (half_le_self ha.le)))
  have hr : IntervalIntegrable f volume (a/2) a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_le_self ha.le)).mpr
      (hi.mono_set (Ioc_subset_Ioc_left (half_pos ha).le))
  have hd := intervalIntegral.integral_comp_sub_left (a := 0) (b := a/2) f a
  simp only [he, sub_zero, sub_half] at hd
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ha.le,
    ← intervalIntegral.integral_of_le (half_pos ha).le,
    ← intervalIntegral.integral_add_adjacent_intervals hl hr, ← hd, two_mul]

theorem integrable_foldedArc (hn : 2 ≤ n) (r : ℝ)
    (hi : IntegrableOn f (Ioo 0 (turn n))) :
    IntegrableOn (foldedArc n r f) (Ioo 0 (π/2)) := by
  unfold foldedArc
  rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet]
  exact ((integrable_radialWeight n hi).mono_set
    (inter_subset_left.trans (Ioo_subset_Ioo_right (half_le_self (turn_half hn).1.le)))).const_mul _

theorem integral_foldedArc (hn : 2 ≤ n) (r : ℝ)
    (hi : IntegrableOn f (Ioo 0 (turn n))) (he : ∀ θ, f (turn n - θ) = f θ) :
    (∫ θ in Ioo 0 (π/2), foldedArc n r f θ) =
      2 * n * r^2 * ∫ θ in Ioo 0 (turn n), radialWeight n θ * f θ := by
  have hu := (half_le_self (turn_half hn).1.le).trans (turn_half hn).2
  unfold foldedArc
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hu),
    integral_const_mul, double_arc (turn_half hn).1 (integrable_radialWeight n hi)
      (fun θ => by simp only [he, radialWeight_reflect hn])]
  ring

/-- Integrate the actual short arm, preserving its full side coefficient. -/
theorem arc_lower (h : StripEntropy S M) (hn : 2 ≤ n) (hp : p ∈ Ioc (0 : ℝ) 1)
    (hr : 0 < r) (hv : 0 ≤ v)
    (hw : IntegrableOn (fun θ => min (θ^p) 1 * fullProfile S r θ) (Ioo 0 (π/2)))
    (hi : IntegrableOn f (Ioo 0 (turn n))) (he : ∀ θ, f (turn n - θ) = f θ)
    (hf : ∀ θ ∈ Ioo 0 (turn n / 2), capDrop S r v θ ≤ f θ) :
    sideFactor n * (∫ θ in Ioo 0 (π/2), capProfile S r v θ) ≤
      2 * n * r^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * f θ) +
      8 * (n : ℝ)^p * (∫ θ in Ioo 0 (π/2), min (θ^p) 1 * fullProfile S r θ) := by
  have hc : IntegrableOn (capProfile S r v) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_capProfile h.site unitMask r v
  have hd := integrable_foldedArc hn r hi
  have hu := hw.const_mul (8 * (n : ℝ)^p)
  rw [← integral_foldedArc hn r hi he, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hd hu]
  refine integral_mono_ae (hc.const_mul _) (hd.add hu) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have ht : θ ∈ Ioo 0 π := ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩
  exact foldedArc_bound hn hp hθ (capDrop_nonneg h.submod h.site hr hv ht)
    (sub_nonneg.mp (profile_residual_nonneg h hr hv hθ)) (hf θ)

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
