module

public import UniqueCFT.Observation.MaskParameter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Uniform, signed small-parameter estimates for the recentered chart.
In a cube of radius L, the local correction is bounded by 3 r L h².
The estimates hold independently of the sign of the global deformation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {b z : Point 2} {h L r : ℝ}

/-- Every point of the cube has squared radius at most 3 L². -/
theorem sqLength_le_three (hz : ∀ i, |z i| ≤ L) :
    sqLength z ≤ 3 * L ^ 2 := by
  rw [← radius_sq, radius, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (z i))]
  calc
    _ ≤ ∑ _ : Fin 3, L ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
    _ = _ := by norm_num

/-- A single numerical smallness threshold keeps both signs away from
the conformal pole throughout the observation cube. -/
theorem specialDenom_lower (hh : 0 ≤ h) (hL : 0 ≤ L) (hsmall : h * L ≤ 1 / 8)
    (hb : sqLength b = h ^ 2) (hz : sqLength z ≤ 3 * L ^ 2) :
    1 / 2 ≤ specialDenom b z := by
  have hcs : (b ⬝ᵥ z) ^ 2 ≤ sqLength b * sqLength z := by
    simpa only [dotProduct, sqLength, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b z
  have ht : b ⬝ᵥ z ≤ 1 / 4 := by
    refine le_of_sq_le_sq (hcs.trans ?_) (by norm_num)
    rw [hb]
    calc
      _ ≤ h ^ 2 * (3 * L ^ 2) := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
      _ = 3 * (h * L) ^ 2 := by ring
      _ ≤ 3 * (1 / 8 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hh hL) hsmall _) (by norm_num)
      _ ≤ _ := by norm_num
  rw [specialDenom, hb, ← radius_sq z]
  linarith [mul_nonneg (sq_nonneg h) (sq_nonneg (radius z))]

/-- The uncorrected parameter is still within twice the leading scale. -/
theorem radius_localParameter_le (hd : 1 / 2 ≤ specialDenom b z) (hr : 0 ≤ r)
    (hh : 0 ≤ h) (hb : sqLength b = h ^ 2) :
    radius (localParameter b z r) ≤ 2 * r * h := by
  have hp : 0 < specialDenom b z := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq, sqLength_localParameter hp, hb]
  calc
    _ ≤ r ^ 2 * (h ^ 2 / (1 / 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd)
        (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg (r * h)]

/-- The cost of replacing the recentered parameter by the signed linear
term is quadratic in h, before applying any Hölder modulus. -/
theorem radius_localParameter_sub_le (hd : 1 / 2 ≤ specialDenom b z) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hb : sqLength b = h ^ 2) (hz : sqLength z ≤ 3 * L ^ 2) :
    radius (localParameter b z r - r • b) ≤ 3 * (r * L * h ^ 2) := by
  have hp : 0 < specialDenom b z := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq, sqLength_localParameter_sub hp, hb]
  have h0 : 0 ≤ sqLength z := (radius_sq z) ▸ sq_nonneg _
  calc
    _ ≤ r ^ 2 * ((h ^ 2) ^ 2 * (3 * L ^ 2) / (1 / 2)) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (r * L * h ^ 2)]

theorem radius_smul_of_sqLength (hr : 0 ≤ r) (hh : 0 ≤ h) (hb : sqLength b = h ^ 2) :
    radius (r • b) = r * h := by
  have h0 : 0 ≤ radius (r • b) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ h0 (mul_nonneg hr hh)).mp
  rw [radius_sq, sqLength_smul, hb, mul_pow]

end UniqueCFT.Observation
end
