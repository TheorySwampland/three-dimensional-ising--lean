module

public import NonzeroQFT.SpectralYukawaHeatPlane
public import NonzeroQFT.SpectralYukawaTransverse
import NonzeroQFT.SpectralYukawaLaplace

/-!
# Yukawa heat weight

The scalar subordination identities in (A15) express the transverse Yukawa slice as an
integral of heat kernels and evaluate the corresponding multiplier in transverse momentum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace NonzeroQFT

/-- The scalar weight in the planar heat-kernel representation of the Yukawa slice. -/
def yukawaHeatWeight (m t s : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) * (s ^ (-(1 / 2 : ℝ)) * Real.exp (-(t ^ 2 / 4) / s - m ^ 2 * s))

theorem yukawaHeatWeight_nonneg (m t : ℝ) {s : ℝ} (hs : 0 < s) :
    0 ≤ yukawaHeatWeight m t s := by
  unfold yukawaHeatWeight
  positivity

@[fun_prop]
theorem measurable_yukawaHeatWeight (m t : ℝ) : Measurable (yukawaHeatWeight m t) := by
  unfold yukawaHeatWeight
  fun_prop

private theorem sqrt_div_four {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (r / 4) = Real.sqrt r / 2 := by
  have hfour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.sqrt_div hr, hfour]

/-- Integrating the planar heat kernel with the scalar weight recovers the Yukawa slice
away from its spacetime singularity. -/
theorem integral_yukawaHeatWeight_mul_heatPlane {m : ℝ} (hm : 0 < m) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (hr : 0 < t ^ 2 + ‖y‖ ^ 2) :
    (∫ s in Ioi 0, yukawaHeatWeight m t s * heatPlane s y) = yukawaSlice m t y := by
  let r := t ^ 2 + ‖y‖ ^ 2
  have hr' : 0 < r := hr
  have ha : 0 < r / 4 := by positivity
  have hb : 0 < m ^ 2 := by positivity
  calc
    (∫ s in Ioi 0, yukawaHeatWeight m t s * heatPlane s y) =
        ∫ s in Ioi 0, (1 / (2 * Real.sqrt Real.pi) * (1 / (4 * Real.pi))) *
          (s ^ (-(3 / 2 : ℝ)) * Real.exp (-(r / 4) / s - m ^ 2 * s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs' : 0 < s := hs
      have hpower : s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) * s⁻¹ := by
        rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + (-1) by norm_num, Real.rpow_add hs',
          Real.rpow_neg_one]
      have hexponent : -(r / 4) / s - m ^ 2 * s =
          (-(t ^ 2 / 4) / s - m ^ 2 * s) + -‖y‖ ^ 2 / (4 * s) := by
        dsimp [r]
        rw [div_mul_eq_div_div]
        ring
      rw [yukawaHeatWeight, heatPlane, hpower, hexponent, Real.exp_add,
        div_mul_eq_div_div]
      simp only [div_eq_mul_inv]
      ring
    _ = yukawaSlice m t y := by
      have hroot : Real.sqrt (r / 4 * m ^ 2) = Real.sqrt r / 2 * m := by
        rw [Real.sqrt_mul ha.le, sqrt_div_four hr'.le, Real.sqrt_sq hm.le]
      rw [integral_const_mul, LaplaceIntegral.laplace_integral_three_halves_power _ _ ha hb,
        Real.sqrt_div Real.pi_nonneg, sqrt_div_four hr'.le, hroot, yukawaSlice]
      change _ = Real.exp (-m * Real.sqrt r) / (4 * Real.pi * Real.sqrt r)
      rw [show -2 * (Real.sqrt r / 2 * m) = -m * Real.sqrt r by ring]
      field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr hr']

/-- The weighted heat multiplier is the time-sliced massive transverse resolvent. -/
theorem integral_yukawaHeatWeight_mul_exp {m : ℝ} (hm : 0 < m) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∫ s in Ioi 0, yukawaHeatWeight m t s * Real.exp (-s * ‖p‖ ^ 2)) =
      Real.exp (-|t| * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) / (2 * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) := by
  let b := m ^ 2 + ‖p‖ ^ 2
  have ha : 0 ≤ t ^ 2 / 4 := by positivity
  have hb : 0 < b := by
    dsimp [b]
    positivity
  calc
    (∫ s in Ioi 0, yukawaHeatWeight m t s * Real.exp (-s * ‖p‖ ^ 2)) =
        ∫ s in Ioi 0, (1 / (2 * Real.sqrt Real.pi)) *
          (s ^ (-(1 / 2 : ℝ)) * Real.exp (-(t ^ 2 / 4) / s - b * s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      have hexponent : -(t ^ 2 / 4) / s - b * s = (-(t ^ 2 / 4) / s - m ^ 2 * s) +
          (-s * ‖p‖ ^ 2) := by
        dsimp [b]
        ring
      simp only [yukawaHeatWeight, hexponent, Real.exp_add, mul_assoc]
    _ = _ := by
      have hroot : Real.sqrt (t ^ 2 / 4 * b) = |t| / 2 * Real.sqrt b := by
        rw [Real.sqrt_mul ha, sqrt_div_four (sq_nonneg t), Real.sqrt_sq_eq_abs]
      rw [integral_const_mul, LaplaceIntegral.laplace_integral_half_power_nonneg _ _ ha hb,
        Real.sqrt_div Real.pi_nonneg, hroot]
      change _ = Real.exp (-|t| * Real.sqrt b) / (2 * Real.sqrt b)
      rw [show -2 * (|t| / 2 * Real.sqrt b) = -|t| * Real.sqrt b by ring]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr hb]

theorem integrableOn_yukawaHeatWeight {m : ℝ} (hm : 0 < m) (t : ℝ) :
    IntegrableOn (yukawaHeatWeight m t) (Ioi 0) := by
  have h := integral_yukawaHeatWeight_mul_exp hm t 0
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one,
    add_zero, Real.sqrt_sq hm.le] at h
  by_contra h_not_integrable
  rw [integral_undef h_not_integrable] at h
  have hpos : 0 < Real.exp (-|t| * m) / (2 * m) := by positivity
  exact hpos.ne h

end NonzeroQFT
