module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radial powers on a plane at fixed nonzero height. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Radial

open MeasureTheory Real Set

/-- Integrate a function of the squared radius. The substitution
`u = r²` absorbs the radial Jacobian. -/
theorem integral_radial (f : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, f (p.1 ^ 2 + p.2 ^ 2)) = π * ∫ u in Ioi (0 : ℝ), f u := by
  have h : 2 * (∫ r in Ioi (0 : ℝ), r * f (r ^ 2)) = ∫ u in Ioi (0 : ℝ), f u := by
    rw [← integral_const_mul]
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_ofNat,
      smul_eq_mul, mul_assoc] using
      (integral_comp_rpow_Ioi_of_pos (g := f) (p := 2) zero_lt_two)
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * f (p.1 ^ 2) := by
      rw [← integral_comp_polarCoord_symm, polarCoord_target]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_pow, ← mul_add, cos_sq_add_sin_sq,
        mul_one]
    _ = (∫ r in Ioi (0 : ℝ), r * f (r ^ 2)) * ∫ _θ in Ioo (-π) π, (1 : ℝ) := by
      rw [← setIntegral_prod_mul]
      simp only [mul_one, Measure.volume_eq_prod]
    _ = _ := by
      rw [setIntegral_const, volume_real_Ioo_of_le (by linarith [pi_pos]), smul_eq_mul,
        mul_one, ← h]
      ring

/-- Inverse powers of squared distance from a point at height `t`. -/
def weight (t : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((t ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ n)⁻¹

/-- Exact mass of the radial weight on either side of the plane. -/
theorem integral_weight {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (∫ p, weight t n p) = π / (((n : ℝ) - 1) * t ^ (2 * (n - 1))) := by
  have h0 := sq_pos_of_ne_zero ht
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  have he : (fun y => t ^ 2 + y) ⁻¹' Ioi (t ^ 2) = Ioi (0 : ℝ) := by
    ext y
    simp
  have hs := (measurePreserving_add_left volume (t ^ 2)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft _).measurableEmbedding (fun y => (y ^ n)⁻¹) (Ioi (t ^ 2))
  rw [he] at hs
  have hpow : -(n : ℝ) + 1 = -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  calc
    _ = π * (∫ y in Ioi (0 : ℝ), ((t ^ 2 + y) ^ n)⁻¹) := by
      simpa only [weight, add_assoc] using integral_radial (fun y => ((t ^ 2 + y) ^ n)⁻¹)
    _ = π * (∫ y in Ioi (t ^ 2), y ^ (-(n : ℝ))) := by
      rw [hs]
      refine congrArg (π * ·) (setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_)
      rw [Real.rpow_neg (h0.le.trans (mem_Ioi.mp hy).le), Real.rpow_natCast]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (neg_lt_neg hn') h0, hpow, Real.rpow_neg h0.le,
        Real.rpow_natCast, ← pow_mul, neg_div_neg_eq, Nat.cast_sub (by omega), Nat.cast_one]
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- The mass is nonzero, which also verifies absolute integrability. -/
theorem integrable_weight {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    Integrable (weight t n) volume := by
  apply Integrable.of_integral_ne_zero
  rw [integral_weight ht hn]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  exact div_ne_zero pi_pos.ne' (mul_ne_zero (sub_ne_zero.mpr hn'.ne') (pow_ne_zero _ ht))

end StressTensor.IsingIII.Covariance.Radial
end
