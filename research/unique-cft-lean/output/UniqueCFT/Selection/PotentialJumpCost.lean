module

public import UniqueCFT.Selection.PotentialJump
import Mathlib.Tactic.Linarith

/-! Two costs control the change of aperture. The deficit below the
quarter-angle is compared by doubling that angle. A fixed positive
subinterval pays for the gap between the quarter and three-eighths
angles. The constants are uniform down to exponent zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Interval

/-- Mean dyadic increment against the work law. -/
def jumpCost (p : ℝ) (H : ℝ → ℝ) :=
  ∫ x in (0 : ℝ)..1, workDensity p x * angleJump H x

/-- Mean positive deficit below the quarter-angle. -/
def lossCost (p : ℝ) (H : ℝ → ℝ) :=
  ∫ x in (0 : ℝ)..1, powerDensity p x * angleLoss H x

/-- A gap measured entirely inside the pure-power region. -/
def middleGap (H : ℝ → ℝ) := H (3 / 8) - H (1 / 4)

variable {H : ℝ → ℝ} {p a b : ℝ}

private theorem restrict_unit {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume a b := by
  apply hi.mono_set
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

theorem AngleReading.jump_interval (h : AngleReading H) (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ u in a..b, workDensity p u * angleJump H u) ≤ jumpCost p H := by
  refine intervalIntegral.integral_mono_interval ha hab hb ?_
    (h.jump_integrable (workDensity.integrable hp))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_nonneg (workDensity.dominates hp hp' hu.1.le).1 (h.nonneg hu)

theorem lossCost_nonneg (H : ℝ → ℝ) (hp : 0 < p) :
    0 ≤ lossCost p H := by
  rw [lossCost, intervalIntegral.integral_of_le zero_le_one]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_nonneg (powerDensity.nonneg hp hu.1.le) (le_max_right _ _)

/-- The entire loss is supported on the lower quarter. -/
theorem AngleReading.loss_quarter (h : AngleReading H) (hp : 0 < p) :
    lossCost p H = ∫ u in (0 : ℝ)..(1 / 4), powerDensity p u * angleLoss H u := by
  have hi := h.loss_integrable (powerDensity.angleDensity hp).integrable
  have ha : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hb : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have he := intervalIntegral.integral_add_adjacent_intervals
    (restrict_unit hi le_rfl ha hb) (restrict_unit hi ha hb le_rfl)
  have hz : (∫ u in (1 / 4 : ℝ)..1, powerDensity p u * angleLoss H u) =
      ∫ _ in (1 / 4 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt (by norm_num : (1 / 4 : ℝ) < 1)]
    intro u hu
    simp only [h.loss_zero (Ioo_subset_Icc_self hu), mul_zero]
  rw [hz, intervalIntegral.integral_zero, add_zero] at he
  exact he.symm

/-- Exact rescaling of the loss integral. -/
theorem AngleReading.loss_double (h : AngleReading H) (hp : 0 < p) :
    (∫ u in (0 : ℝ)..(1 / 2), powerDensity p u * angleLoss H (u / 2)) =
      (2 : ℝ) ^ p * lossCost p H := by
  let f := fun u => powerDensity p u * angleLoss H (u / 2)
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1 / 4) f 2
  rw [mul_zero, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    smul_eq_mul, ← intervalIntegral.integral_const_mul] at he
  refine he.symm.trans ?_
  rw [h.loss_quarter hp, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt (by norm_num : (0 : ℝ) < 1 / 4)]
  intro u hu
  simp only [f, show (2 : ℝ) * u / 2 = u by ring, ← mul_assoc,
    powerDensity.double p (Ioo_subset_Ioc_self hu)]

/-- Absorb the low-angle cost with a uniform coefficient by using
2^p − 1 ≥ p log 2. -/
theorem AngleReading.loss_bound (h : AngleReading H) (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    p * lossCost p H ≤ 2 / Real.log 2 * jumpCost p H := by
  have hlt : p < 1 := by linarith only [hp']
  have hi := (powerDensity.angleDensity hp).integrable
  have hn := h.loss_integrable hi
  have hj := h.jump_integrable (workDensity.integrable hp)
  have hh : IntervalIntegrable (fun u => powerDensity p u * angleLoss H (u / 2)) volume 0 1 := by
    obtain ⟨B, hB⟩ := h.bounded
    have hm := h.measurable
    refine interval_mul_bounded (B := B + B) hi (by unfold angleLoss; fun_prop) ?_
    intro u hu
    rw [angleLoss, abs_of_nonneg (le_max_right _ _)]
    have hb : 0 ≤ B := (abs_nonneg _).trans (hB _ hu)
    exact max_le ((le_abs_self _).trans ((abs_sub _ _).trans
      (add_le_add (hB _ (by norm_num)) (hB _ (half_mem hu))))) (add_nonneg hb hb)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf' : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hhalf
    (restrict_unit hh le_rfl hhalf hhalf')
    (restrict_unit (hn.add (hj.const_mul 2)) le_rfl hhalf hhalf') (by
      intro u hu
      have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans hhalf'⟩
      have hρ := powerDensity.nonneg hp hu.1.le
      have hV : powerDensity p u ≤ 2 * workDensity p u := by
        linarith only [workDensity.lower hp hlt hu.1.le, mul_le_mul_of_nonneg_right hp' hρ]
      have ha := mul_le_mul_of_nonneg_left (h.half_loss hu') hρ
      linarith only [ha, mul_le_mul_of_nonneg_right hV (h.nonneg hu')])
  rw [h.loss_double hp, intervalIntegral.integral_add (restrict_unit hn le_rfl hhalf hhalf')
    ((restrict_unit hj le_rfl hhalf hhalf').const_mul 2), intervalIntegral.integral_const_mul] at he
  have hl : (∫ u in (0 : ℝ)..(1 / 2), powerDensity p u * angleLoss H u) ≤ lossCost p H := by
    refine intervalIntegral.integral_mono_interval le_rfl hhalf hhalf' ?_ hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (powerDensity.nonneg hp hu.1.le) (le_max_right _ _)
  have hpow : Real.log 2 * p + 1 ≤ (2 : ℝ) ^ p := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.add_one_le_exp _
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  linarith only [mul_le_mul_of_nonneg_right hpow (lossCost_nonneg H hp), he, hl,
    h.jump_interval hp hlt le_rfl hhalf hhalf']

/-- The observed band from three eighths to one half sees the full
middle gap at each point and has work density at least p/2. -/
theorem AngleReading.middle_bound (h : AngleReading H) (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    p * middleGap H ≤ 16 * jumpCost p H := by
  have ha : (0 : ℝ) ≤ 3 / 8 := by norm_num
  have hb : (3 / 8 : ℝ) ≤ 1 / 2 := by norm_num
  have hc : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hgap : 0 ≤ middleGap H :=
    sub_nonneg.mpr (h.mono (by norm_num) (by norm_num) (by norm_num))
  have he := intervalIntegral.integral_mono_on hb
    (intervalIntegrable_const (c := p / 2 * middleGap H))
    (restrict_unit (h.jump_integrable (workDensity.integrable hp)) ha hb hc) (by
      intro u hu
      have hmem : u ∈ Ioc (0 : ℝ) 1 := ⟨by linarith only [hu.1], hu.2.trans hc⟩
      have h₁ := h.mono (show (3 / 8 : ℝ) ∈ Ioc (0 : ℝ) 1 by norm_num) hmem hu.1
      have h₂ := h.mono (half_mem hmem) (show (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 by norm_num)
        (by linarith only [hu.2])
      exact mul_le_mul (workDensity.half_lower hp hp' ⟨hmem.1, hu.2⟩)
        (sub_le_sub h₁ h₂) hgap (workDensity.dominates hp (by linarith only [hp']) hmem.1.le).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  linarith only [he, h.jump_interval hp (by linarith only [hp']) ha hb hc]

end UniqueCFT.Selection
end
