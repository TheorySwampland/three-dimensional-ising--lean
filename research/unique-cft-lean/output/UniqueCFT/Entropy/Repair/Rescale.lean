module

public import UniqueCFT.Entropy.Repair.Limit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Fubini and the affine change of variable on each vertical fiber.
Localization makes the integration rectangle independent of the angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Sweep Filter Set MeasureTheory

variable {S : Finset Site → ℝ} {M : ℝ} {g : CapGraph}
  {P Q : Set ℂ} {h : ℝ} {f : ℂ → ℝ}

theorem slice_integral (hi : Integrable f) :
    (∫ z, f z) = ∫ x, ∫ y, f (Complex.mk x y) := by
  have he := Complex.volume_preserving_equiv_real_prod.symm
  have hh := (he.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hi
  rw [← he.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding]
  exact integral_prod _ hh

theorem rescale (hi : Integrable f) (hp : 0 < h) (hs : h < 1 / 16)
    (hz : ∀ z, (z ∈ g.body ↔ z ∈ g.moved h) → f z = 0) :
    (∫ z, f z) / h = ∫ x in Ioo (-(g.T / 2)) (g.T / 2),
      ∫ w in Ioo (-(5 * g.T)) (5 * g.T), f (g.offset x w h) := by
  have he (x : ℝ) : (∫ y, f (Complex.mk x y)) / h = ∫ w, f (g.offset x w h) := by
    have ha := Measure.integral_comp_mul_left
      (fun y : ℝ => f (Complex.mk x (g.height x + y))) h
    rw [abs_of_pos (inv_pos.mpr hp), smul_eq_mul, integral_add_left_eq_self
      (fun y : ℝ => f (Complex.mk x y)) (g.height x), inv_mul_eq_div] at ha
    exact ha.symm
  have hx (x : ℝ) (hw : x ∉ Ioo (-(g.T / 2)) (g.T / 2)) :
      (∫ w, f (g.offset x w h)) = 0 := by
    have hb (w : ℝ) : f (g.offset x w h) = 0 := by
      apply hz
      by_contra ht
      exact hw (abs_lt.mp (localized hp hs ht).1)
    simp_rw [hb]
    exact integral_zero _ _
  rw [slice_integral hi, ← integral_div]
  simp_rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx]
  apply integral_congr_ae
  filter_upwards with x
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  apply hz
  by_contra ht
  have ht := (localized hp hs ht).2
  change |g.height x + h * w - g.height x| < h * (5 * g.T) at ht
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hp, mul_lt_mul_iff_right₀ hp] at ht
  exact hw (abs_lt.mp ht)

theorem rescale_gain (hm : SiteBound S M) (hp : 0 < h) (hs : h < 1 / 16)
    (ha : Window P) (hb : Window Q) :
    (∫ z, gain S g.body (g.moved h) P Q z) / h = ∫ x in Ioo (-(g.T / 2)) (g.T / 2),
      ∫ w in Ioo (-(5 * g.T)) (5 * g.T), gain S g.body (g.moved h) P Q (g.offset x w h) := by
  have h₁ := (window_moved g h).sdiff (window_body g)
  have h₂ := (window_body g).sdiff (window_moved g h)
  apply rescale (((pressure_integrable hm ha h₁).integrable_indicator h₁.measurable).sub
    ((pressure_integrable hm hb h₂).integrable_indicator h₂.measurable)) hp hs
  intro z hz
  simp [hz]

end UniqueCFT.Entropy.Repair
end
