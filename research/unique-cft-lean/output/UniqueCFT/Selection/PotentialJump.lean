module

public import UniqueCFT.Selection.PotentialWorkDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A dyadic difference controls the cost of changing aperture. This
file records the scalar ingredients on a normalized angular line. The
reading may jump and is required to be monotone only on (0,1]. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Interval Topology

/-- Increment from half an angle to the full angle. -/
def angleJump (H : ℝ → ℝ) (x : ℝ) := H x - H (x / 2)

/-- Positive deficit below the reading at one quarter. -/
def angleLoss (H : ℝ → ℝ) (x : ℝ) := max (H (1 / 4) - H x) 0

/-- Uniform estimate on the unscaled angular observation. -/
structure AngleReading (H : ℝ → ℝ) : Prop where
  measurable : Measurable H
  bounded : ∃ B : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, |H x| ≤ B
  mono : MonotoneOn H (Ioc 0 1)

variable {H : ℝ → ℝ} {p u : ℝ}

theorem AngleReading.half_mem (hu : u ∈ Ioc (0 : ℝ) 1) : u / 2 ∈ Ioc (0 : ℝ) 1 :=
  ⟨half_pos hu.1, (half_lt_self hu.1).le.trans hu.2⟩

theorem AngleReading.nonneg (h : AngleReading H) (hu : u ∈ Ioc (0 : ℝ) 1) :
    0 ≤ angleJump H u := sub_nonneg.mpr (h.mono (half_mem hu) hu (half_lt_self hu.1).le)

theorem AngleReading.loss_zero (h : AngleReading H) (hu : u ∈ Icc (1 / 4 : ℝ) 1) :
    angleLoss H u = 0 :=
  max_eq_right (sub_nonpos.mpr (h.mono (by norm_num)
    ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2⟩ hu.1))

theorem AngleReading.half_loss (h : AngleReading H) (hu : u ∈ Ioc (0 : ℝ) 1) :
    angleLoss H (u / 2) ≤ angleLoss H u + angleJump H u := by
  refine max_le ?_ (add_nonneg (le_max_right _ _) (h.nonneg hu))
  unfold angleJump
  linarith only [show H (1 / 4) - H u ≤ angleLoss H u from le_max_left _ _]

/-- Integrability after multiplying an interval density by a bounded
measurable reading. The endpoints may have arbitrary values. -/
theorem interval_mul_bounded {f g : ℝ → ℝ} {B : ℝ}
    (hi : IntervalIntegrable f volume 0 1) (hm : Measurable g)
    (hb : ∀ u ∈ Ioc (0 : ℝ) 1, |g u| ≤ B) :
    IntervalIntegrable (fun u => f u * g u) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
  apply Integrable.mul_bdd hi hm.aestronglyMeasurable (c := B)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (Real.norm_eq_abs _).le.trans (hb u hu)

theorem AngleReading.integrable {f : ℝ → ℝ} (h : AngleReading H)
    (hi : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun u => f u * H u) volume 0 1 := by
  obtain ⟨_, hb⟩ := h.bounded
  exact interval_mul_bounded hi h.measurable hb

theorem AngleReading.jump_integrable {f : ℝ → ℝ} (h : AngleReading H)
    (hi : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun u => f u * angleJump H u) volume 0 1 := by
  obtain ⟨B, hb⟩ := h.bounded
  have hm := h.measurable
  refine interval_mul_bounded (B := B + B) hi (by unfold angleJump; fun_prop) ?_
  exact fun _ hu => (abs_sub _ _).trans (add_le_add (hb _ hu) (hb _ (half_mem hu)))

theorem AngleReading.loss_integrable {f : ℝ → ℝ} (h : AngleReading H)
    (hi : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun u => f u * angleLoss H u) volume 0 1 := by
  obtain ⟨B, hb⟩ := h.bounded
  have hm := h.measurable
  refine interval_mul_bounded (B := B + B) hi (by unfold angleLoss; fun_prop) ?_
  intro x hx
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hb x hx)
  rw [angleLoss, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans
    ((abs_sub _ _).trans (add_le_add (hb _ (by norm_num)) (hb _ hx)))) (add_nonneg h₀ h₀)

/-- The derivative of the cutoff contributes a nonnegative high-angle term. -/
theorem workDensity.lower (hp : 0 < p) (hp' : p < 1) (hu : 0 ≤ u) :
    (1 - p) * powerDensity p u ≤ workDensity p u :=
  (le_inv_mul_iff₀ (sub_pos.mpr hp')).mp (workDensity.dominates hp hp' hu).2

theorem workDensity.upper_zero (p : ℝ) (hu : 3 / 4 < u) : workDensity p u = 0 := by
  have he : angleCut =ᶠ[𝓝 u] fun _ => 0 :=
    (le_mem_nhds hu : ∀ᶠ x in 𝓝 u, 3 / 4 ≤ x).mono fun _ hx => angleCut.upper hx
  rw [workDensity, powerDensity, angleCut.upper hu.le, he.deriv_eq]
  simp

/-- Quantitative lower bound on the whole lower half of the angle range. -/
theorem workDensity.half_lower (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    p / 2 ≤ workDensity p u := by
  have hlt : p < 1 := by linarith only [hp']
  have hc : p ≤ (angleMass p)⁻¹ := by
    have he := one_div_le_one_div_of_le (angleMass.positive hp) (angleMass.bounds hp).2
    simpa only [one_div, inv_inv] using he
  have hu' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu.1
    (show u ≤ 1 by linarith only [hu.2]) (sub_nonpos.mpr hlt.le)
  have hρ : p ≤ powerDensity p u := by
    rw [powerDensity, angleCut.lower hu.2, mul_one]
    exact hc.trans (le_mul_of_one_le_right (hp.le.trans hc) hu')
  have he := mul_le_mul (show 1 / 2 ≤ 1 - p by linarith only [hp']) hρ hp.le
    (sub_nonneg.mpr hlt.le)
  exact (show p / 2 ≤ (1 - p) * powerDensity p u by linarith only [he]).trans
    (workDensity.lower hp hlt hu.1.le)

/-- Exact dyadic homogeneity where the cutoff is constant. -/
theorem powerDensity.double (p : ℝ) (hu : u ∈ Ioc (0 : ℝ) (1 / 4)) :
    2 * powerDensity p (2 * u) = (2 : ℝ) ^ p * powerDensity p u := by
  rw [powerDensity, powerDensity, angleCut.lower (by linarith only [hu.2] : 2 * u ≤ 1 / 2),
    angleCut.lower (by linarith only [hu.2] : u ≤ 1 / 2),
    mul_rpow (by norm_num) hu.1.le, rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
  ring

end UniqueCFT.Selection
end
