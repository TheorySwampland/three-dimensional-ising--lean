module

public import UniqueCFT.Entropy.Inner.Drop
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Finite contact as the integral of angular charge differences. The
relative front length supplies the second factor of the disk radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real
variable {S : Finset Site → ℝ} {c ε r a b θ : ℝ} {w : ℝ → ℝ}

theorem integral_relative (hr : 0 < r) (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ t in Ico 0 (a*r), f t) = ∫ s in Ico 0 a, r * f (s*r) := by
  rw [integral_const_mul, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (mul_nonneg ha hr.le),
    ← intervalIntegral.integral_of_le ha]
  simpa only [zero_mul, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := a) f r).symm

theorem capCharge_mono (h : Submodular S) (hb : SiteBound S c) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) :
    MonotoneOn (fun v => capCharge S r v θ) (Ici 0) := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (capDrop_mono h hb hr hθ hx hy hxy)
    (mul_nonneg (sq_nonneg _) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)

theorem capCharge_zero (S : Finset Site → ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) :
    capCharge S r 0 θ = 0 := by
  rw [capCharge, capDrop_zero S hr hθ, mul_zero]

theorem capCharge_nonneg (h : Submodular S) (hb : SiteBound S c) (hr : 0 < r)
    (ha : 0 ≤ a) (hθ : θ ∈ Ioo 0 π) :
    0 ≤ capCharge S r a θ :=
  (capCharge_zero S hr hθ).symm.le.trans (capCharge_mono h hb hr hθ le_rfl ha ha)

theorem capCharge_abs_le (hb : SiteBound S c) (r a θ : ℝ) :
    |capCharge S r a θ| ≤ r^2 * (2*c) := by
  rw [capCharge, capDrop, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), two_mul]
  exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _))
    ((abs_sub _ _).trans (add_le_add (rootMean_abs_le hb _) (frontDensity_abs_le hb _ _)))
    (abs_nonneg _) (sq_nonneg _)

theorem measurable_capCharge (S : Finset Site → ℝ) (r : ℝ) :
    Measurable (Function.uncurry (capCharge S r)) := by
  change Measurable (fun p : ℝ × ℝ => r ^ 2 * sin p.2 *
    (rootMean S r - frontDensity S r (capPoint r (p.1*r) p.2)))
  exact ((continuous_sin.measurable.comp measurable_snd).const_mul _).mul
    (measurable_const.sub ((measurable_frontDensity S r).comp
      (measurable_capPoint measurable_const (measurable_fst.mul_const r) measurable_snd)))

/-- Exact angular formula on the lattice. Angles θ and π−θ are tested
with the same weight but their information values need not agree. -/
theorem relativeContact_angle (ht : TranslationInvariant S) (hb : SiteBound S c)
    (hr : 0 < r) (hm : Mask (angleMask w) ε) (ha : 0 ≤ a) (hb' : 0 ≤ b) :
    relativeContact S r (angleMask w r) a b =
      ∫ s in Ico 0 a, ∫ θ in Ioo 0 π, w (min θ (π-θ)) *
        (capCharge S r (s+b) θ - capCharge S r s θ) := by
  rw [relativeContact, weightedContact, capReading_angle ht hb (window_wing _ _ _) hr _
    (hm.at_radius _) (hm.abs_le_one _), integral_relative hr ha]
  refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht' => ?_
  rw [probeDensity_wing hb hr hs.1 hb' ht', angleMask,
    tipAngle_capPoint hr _ (Ioo_subset_Icc_self ht'), capCharge, capCharge]
  ring

end UniqueCFT.Entropy.Sweep.Inner
end
