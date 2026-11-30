module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Transverse mass of the three-dimensional Yukawa kernel

On the time slice at `t`, the integral of the massive Yukawa kernel is
`exp (-m * |t|) / (2 * m)`, including the integrable singularity at time zero.
This is the scalar integral in formula (A6) of the rotation audit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace NonzeroQFT

/-- The Yukawa kernel `exp (-m R) / (4π R)` on a two-dimensional time slice. -/
def yukawaSlice (m t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-m * Real.sqrt (t ^ 2 + ‖y‖ ^ 2)) / (4 * Real.pi * Real.sqrt (t ^ 2 + ‖y‖ ^ 2))

theorem yukawaSlice_nonneg (m t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ yukawaSlice m t y := by
  unfold yukawaSlice
  positivity

@[fun_prop]
theorem measurable_yukawaSlice (m t : ℝ) : Measurable (yukawaSlice m t) := by
  unfold yukawaSlice
  fun_prop

/-- The time-zero kernel dominates every time slice away from the origin. -/
theorem yukawaSlice_le_zero_time {m : ℝ} (hm : 0 ≤ m) (t : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    yukawaSlice m t y ≤ yukawaSlice m 0 y := by
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr : ‖y‖ ≤ Real.sqrt (t ^ 2 + ‖y‖ ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith [sq_nonneg t]
  simp only [yukawaSlice, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq (norm_nonneg y)]
  exact div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hm (sub_nonneg.mpr hr)])) (by positivity)
    (mul_le_mul_of_nonneg_left hr (by positivity))

private theorem image_Ioi_yukawa_radius (t : ℝ) :
    (fun r : ℝ ↦ Real.sqrt (t ^ 2 + r ^ 2)) '' Ioi 0 = Ioi |t| := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [mem_Ioi, Real.lt_sqrt (abs_nonneg t), sq_abs]
    have hr' : 0 < r := hr
    exact lt_add_of_pos_right _ (sq_pos_of_pos hr')
  · intro hu
    have hu' : |t| < u := hu
    have hu_pos : 0 < u := (abs_nonneg t).trans_lt hu'
    have ht_lt : 0 < u ^ 2 - t ^ 2 :=
      sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hu_pos]))
    refine ⟨Real.sqrt (u ^ 2 - t ^ 2), Real.sqrt_pos.2 ht_lt, ?_⟩
    change Real.sqrt (t ^ 2 + Real.sqrt (u ^ 2 - t ^ 2) ^ 2) = u
    rw [Real.sq_sqrt ht_lt.le, add_comm (t ^ 2), sub_add_cancel, Real.sqrt_sq hu_pos.le]

private theorem strictMonoOn_yukawa_radius (t : ℝ) :
    StrictMonoOn (fun r : ℝ ↦ Real.sqrt (t ^ 2 + r ^ 2)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  exact Real.sqrt_lt_sqrt (by positivity)
    (add_lt_add_right ((sq_lt_sq₀ hx'.le hy'.le).2 hxy) _)

private theorem hasDerivWithinAt_yukawa_radius (t r : ℝ) (hr : r ∈ Ioi 0) :
    HasDerivWithinAt (fun x : ℝ ↦ Real.sqrt (t ^ 2 + x ^ 2))
      (r / Real.sqrt (t ^ 2 + r ^ 2)) (Ioi 0) r := by
  have hr' : 0 < r := hr
  have hrad : 0 < t ^ 2 + r ^ 2 := by positivity
  have hsqrt := ((hasDerivAt_pow 2 r).const_add (t ^ 2)).sqrt hrad.ne'
  apply HasDerivAt.hasDerivWithinAt
  convert hsqrt using 1
  norm_num
  field_simp [Real.sqrt_ne_zero'.2 hrad]

private theorem yukawa_radial_changeVariable (m t : ℝ) :
    (IntegrableOn (fun r : ℝ ↦ r * (Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
      (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2)))) (Ioi 0) ↔
      IntegrableOn (fun u : ℝ ↦ Real.exp (-m * u) / (4 * Real.pi)) (Ioi |t|)) ∧
    (∫ r in Ioi 0, r * (Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
      (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2)))) =
      ∫ u in Ioi |t|, Real.exp (-m * u) / (4 * Real.pi) := by
  have hEq := fun (r : ℝ) (hr : r ∈ Ioi 0) ↦ show
      |r / Real.sqrt (t ^ 2 + r ^ 2)| • (Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
        (4 * Real.pi)) = r * (Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
          (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2))) from by
    have hr' : 0 < r := hr
    rw [abs_of_nonneg (by positivity), smul_eq_mul, div_mul_div_comm, mul_comm (Real.sqrt _),
      mul_div_assoc]
  constructor
  · rw [← image_Ioi_yukawa_radius, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (hasDerivWithinAt_yukawa_radius t)
      (strictMonoOn_yukawa_radius t).injOn]
    exact integrableOn_congr_fun (fun r hr ↦ (hEq r hr).symm) measurableSet_Ioi
  · rw [← image_Ioi_yukawa_radius, integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (hasDerivWithinAt_yukawa_radius t)
      (strictMonoOn_yukawa_radius t).injOn]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ (hEq r hr).symm)

/-- The radial Yukawa kernel with the planar radial Jacobian is integrable. -/
private theorem integrableOn_yukawa_radial (m t : ℝ) (hm : 0 < m) :
    IntegrableOn (fun r : ℝ ↦ r * (Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
      (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2)))) (Ioi 0) :=
  (yukawa_radial_changeVariable m t).1.mpr
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) |t|).div_const _)

/-- Radial integration leaves exponential decay in the fixed coordinate. -/
private theorem integral_yukawa_radial (m t : ℝ) (hm : 0 < m) :
    (∫ r in Ioi 0, r * (Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
      (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2)))) =
      Real.exp (-m * |t|) / (4 * Real.pi * m) := by
  rw [(yukawa_radial_changeVariable m t).2, integral_div,
    integral_exp_mul_Ioi (neg_neg_of_pos hm), neg_div_neg_eq, div_div, mul_comm m]

private theorem radial_yukawaSlice (m t : ℝ) :
    (∫ y, yukawaSlice m t y) =
      (2 * Real.pi) * ∫ r in Ioi (0 : ℝ),
        r * (Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
          (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2))) := by
  have h := integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 2)) volume
    (fun r : ℝ => Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
      (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2)))
  simpa [yukawaSlice, Measure.real, ENNReal.toReal_ofReal Real.pi_nonneg,
    smul_eq_mul, two_mul, add_mul] using h

/-- Each transverse slice is integrable, including the singular slice at time zero. -/
theorem integrable_yukawaSlice {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Integrable (yukawaSlice m t) := by
  apply (integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 2)) volume
    (f := fun r : ℝ => Real.exp (-m * Real.sqrt (t ^ 2 + r ^ 2)) /
      (4 * Real.pi * Real.sqrt (t ^ 2 + r ^ 2)))).mpr
  simpa [smul_eq_mul] using integrableOn_yukawa_radial m t hm

/-- Exact transverse mass in the Fourier bound (A6) of the rotation audit. -/
theorem integral_yukawaSlice {m : ℝ} (hm : 0 < m) (t : ℝ) :
    (∫ y, yukawaSlice m t y) = Real.exp (-m * |t|) / (2 * m) := by
  rw [radial_yukawaSlice, integral_yukawa_radial m t hm]
  field_simp [Real.pi_ne_zero]
  ring

end NonzeroQFT
