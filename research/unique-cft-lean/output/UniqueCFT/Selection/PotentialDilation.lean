module

public import UniqueCFT.Selection.PotentialWorkDensity
import Mathlib.Tactic.Linarith

/-! Dilation of the physical aperture with the angular argument held
fixed. All dependence on the displacement is transferred to a smooth
factor multiplying the original integrable power singularity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Interval Topology

/-- Integrable singular part of the angular law. -/
def angularBase (p x : ℝ) := (angleMass p)⁻¹ * x ^ (p - 1)

/-- Smooth factor after moving the aperture by log-speed v for time h. -/
def angleFactor (p v h x : ℝ) := exp (v * h * p) * angleCut (exp (v * h) * x)

/-- Derivative in h of the smooth factor. -/
def factorRate (p v h x : ℝ) :=
  exp (v * h * p) * (v * p) * angleCut (exp (v * h) * x) +
    exp (v * h * p) * (deriv angleCut (exp (v * h) * x) * (exp (v * h) * v * x))

theorem angleFactor.hasDerivAt (p v h x : ℝ) :
    HasDerivAt (fun u => angleFactor p v u x) (factorRate p v h x) h := by
  have hv : HasDerivAt (fun u => v * u) v h := by
    simpa only [mul_one] using (hasDerivAt_id' h).const_mul v
  have hg := (angleCut.smooth.differentiable (by simp) (exp (v * h) * x)).hasDerivAt
  have hx := hg.comp h (hv.exp.mul_const x)
  exact ((hv.mul_const p).exp).mul hx

theorem angleFactor.zero (p v x : ℝ) : angleFactor p v 0 x = angleCut x := by
  simp [angleFactor]

theorem angularBase.zero_factor (p v x : ℝ) :
    angularBase p x * angleFactor p v 0 x = powerDensity p x := by
  rw [angleFactor.zero, angularBase, powerDensity, mul_assoc]

/-- The signed derivative of the normalized law is the difference
between the table and work densities. -/
theorem angularBase.zero_rate (p v : ℝ) {x : ℝ} (hx : 0 < x) :
    angularBase p x * factorRate p v 0 x = v * (powerDensity p x - workDensity p x) := by
  have he : x ^ (p - 1) * x = x ^ p := by
    rw [← rpow_add_one hx.ne', sub_add_cancel]
  simp only [factorRate, mul_zero, zero_mul, exp_zero, one_mul,
    angularBase, workDensity, powerDensity]
  conv_rhs => rw [← he]
  ring

theorem angleFactor.rescale (p v h : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    exp (v * h) * powerDensity p (exp (v * h) * x) =
      angularBase p x * angleFactor p v h x := by
  unfold powerDensity angularBase angleFactor
  rw [Real.mul_rpow (exp_pos _).le hx, Real.rpow_sub_one (exp_pos _).ne', Real.exp_mul (v * h)]
  field_simp

private theorem powerDensity.same_interval (p : ℝ) (H : ℝ → ℝ) (a : ℝ)
    (ha : 3 / 4 ≤ a) :
    (∫ x in (0 : ℝ)..1, powerDensity p x * H x) =
      ∫ x in (0 : ℝ)..a, powerDensity p x * H x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le
    (by linarith only [ha] : 0 ≤ a), ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ≤ 0
  · simp [hx.not_gt]
  by_cases hu : 3 / 4 ≤ x
  · simp [indicator, powerDensity, angleCut.upper hu]
  · have hu' : x ≤ a := (le_of_not_ge hu).trans ha
    have hx' : x ≤ 1 := by linarith only [hu]
    simp [lt_of_not_ge hx, hu', hx']

/-- The scaled-density formula uses no regularity of the raw angular
reading. The upper cutoff suppresses the strip between the two domains. -/
theorem angleAverage.rescale (p v ε h : ℝ) (H : ℝ → ℝ) (hh : 3 / 4 ≤ exp (v * h)) :
    angleAverage (powerDensity p) H (ε * exp (-(v * h))) =
      ∫ x in (0 : ℝ)..1, (angularBase p x * angleFactor p v h x) * H (ε * x) := by
  let f (x : ℝ) := powerDensity p x * H (ε * exp (-(v * h)) * x)
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f (exp (v * h))
  rw [mul_zero, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at he
  refine (powerDensity.same_interval p (fun x => H (ε * exp (-(v * h)) * x)) _ hh).trans
    (he.symm.trans ?_)
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt zero_lt_one]
  intro x hx
  have hcancel : ε * exp (-(v * h)) * (exp (v * h) * x) = ε * x := by
    rw [mul_assoc, ← mul_assoc (exp (-(v * h))), ← exp_add, neg_add_cancel, exp_zero, one_mul]
  simp only [f, hcancel, ← mul_assoc, angleFactor.rescale p v h hx.1.le]

/-- Compactness gives a uniform bound for both the factor and its first
derivative in the normalized angle. -/
theorem angleFactor.bounds (p v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      |angleFactor p v h x| ≤ C ∧ |factorRate p v h x| ≤ C := by
  have hc := angleCut.smooth.continuous
  have hd := angleCut.smooth.continuous_deriv (by simp)
  have hf : Continuous (fun z : ℝ × ℝ =>
      |angleFactor p v z.1 z.2| + |factorRate p v z.1 z.2|) := by
    unfold angleFactor factorRate
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC (0, 0) (by norm_num)), ?_⟩
  intro h hh x hx
  have he := hC (h, x) ⟨hh, hx⟩
  simp only [Real.norm_eq_abs] at he
  have hh' := (le_abs_self _).trans he
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hh',
    (le_add_of_nonneg_left (abs_nonneg _)).trans hh'⟩

end UniqueCFT.Selection
end
