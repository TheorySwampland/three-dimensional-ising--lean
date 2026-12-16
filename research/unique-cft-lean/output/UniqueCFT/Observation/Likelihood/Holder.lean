module

public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fractional modulus for log increments. Subadditivity of the fractional
power lets us dispense with positive moments of the two test densities.
Only the input density needs a positive moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

variable {u v a g δ : ℝ}

/-- One-sided Hölder control of the log with the smaller density in the
denominator. It is valid also at zero separation. -/
theorem log_increment_le_rpow_of_le (hu : 0 < u) (huv : u ≤ v) (ha : 0 < a) (ha' : a ≤ 1) :
    a * |Real.log v - Real.log u| ≤ |v - u| ^ a * u ^ (-a) := by
  have hv := hu.trans_le huv
  have hup := Real.rpow_pos_of_pos hu a
  have hvp := Real.rpow_pos_of_pos hv a
  have hs := Real.rpow_add_le_add_rpow (sub_nonneg.mpr huv) hu.le ha.le ha'
  rw [sub_add_cancel] at hs
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu huv)),
    abs_of_nonneg (sub_nonneg.mpr huv), Real.rpow_neg hu.le, ← div_eq_mul_inv]
  calc
    a * (Real.log v - Real.log u) = Real.log (v ^ a / u ^ a) := by
      rw [Real.log_div hvp.ne' hup.ne', Real.log_rpow hv, Real.log_rpow hu, mul_sub]
    _ ≤ v ^ a / u ^ a - 1 := Real.log_le_sub_one_of_pos (div_pos hvp hup)
    _ ≤ _ := by
      rw [div_sub_one hup.ne', div_le_div_iff_of_pos_right hup]
      linarith

/-- The local integrable majorant consists of three unmixed moments.
Its exponent δ is the loss in the Lipschitz estimate after integration. -/
def localMoment (δ u v g : ℝ) : ℝ :=
  (g ^ (2 / δ) + u ^ (-(4 * (1 - δ) / δ)) + v ^ (-(4 * (1 - δ) / δ))) / 2

theorem localMoment_nonneg (δ : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    0 ≤ localMoment δ u v g := by
  unfold localMoment
  positivity

private theorem weight_le_moment (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : 0 ≤ g) (hδ : 0 < δ) :
    g * (u ^ (-(1 - δ))) ^ 2 ≤ (localMoment δ u v g) ^ δ := by
  have hg' : (g ^ δ⁻¹) ^ 2 = g ^ (2 / δ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hg]
    congr 1
    ring
  have hu' : (((u ^ (-(1 - δ))) ^ 2) ^ δ⁻¹) ^ 2 = u ^ (-(4 * (1 - δ) / δ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (sq_nonneg _), ← Real.rpow_two,
      ← Real.rpow_mul (Real.rpow_nonneg hu _), ← Real.rpow_mul hu]
    congr 1
    ring
  have hp : 0 ≤ g * (u ^ (-(1 - δ))) ^ 2 := mul_nonneg hg (sq_nonneg _)
  have hw : (g * (u ^ (-(1 - δ))) ^ 2) ^ δ⁻¹ ≤ localMoment δ u v g := by
    rw [Real.mul_rpow hg (sq_nonneg _), localMoment, ← hg', ← hu']
    linarith [sq_nonneg (g ^ δ⁻¹ - ((u ^ (-(1 - δ))) ^ 2) ^ δ⁻¹),
      Real.rpow_nonneg hv (-(4 * (1 - δ) / δ))]
  simpa only [Real.rpow_inv_rpow hp hδ.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg hp _) hw hδ.le

private theorem weighted_log_square_le_of_le (hu : 0 < u) (huv : u ≤ v)
    (hg : 0 ≤ g) (hδ : 0 < δ) (hδ' : δ < 1) :
    g * (Real.log v - Real.log u) ^ 2 ≤
      ((1 - δ)⁻¹) ^ 2 * (((v - u) ^ 2) ^ (1 - δ) * (localMoment δ u v g) ^ δ) := by
  have ha := sub_pos.mpr hδ'
  have hs := log_increment_le_rpow_of_le hu huv ha (sub_le_self _ hδ.le)
  have hx := pow_le_pow_left₀ (mul_nonneg ha.le (abs_nonneg _)) hs 2
  rw [mul_pow, sq_abs, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg _), mul_comm (1 - δ),
    Real.rpow_natCast_mul (abs_nonneg _), sq_abs] at hx
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos ha 2)]
  calc
    _ = g * ((1 - δ) ^ 2 * (Real.log v - Real.log u) ^ 2) := by ring
    _ ≤ g * (((v - u) ^ 2) ^ (1 - δ) * (u ^ (-(1 - δ))) ^ 2) :=
      mul_le_mul_of_nonneg_left hx hg
    _ = ((v - u) ^ 2) ^ (1 - δ) * (g * (u ^ (-(1 - δ))) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_le_moment hu.le (hu.le.trans huv) hg hδ)
      (Real.rpow_nonneg (sq_nonneg _) _)

/-- Pointwise estimate prepared for Hölder with exponents 1/(1−δ) and 1/δ. -/
theorem weighted_log_square_le (hu : 0 < u) (hv : 0 < v)
    (hg : 0 ≤ g) (hδ : 0 < δ) (hδ' : δ < 1) :
    g * (Real.log v - Real.log u) ^ 2 ≤
      ((1 - δ)⁻¹) ^ 2 * (((v - u) ^ 2) ^ (1 - δ) * (localMoment δ u v g) ^ δ) := by
  rcases le_total u v with h | h
  · exact weighted_log_square_le_of_le hu h hg hδ hδ'
  · have he : localMoment δ u v g = localMoment δ v u g := by
      unfold localMoment
      ring
    rw [sub_sq_comm, sub_sq_comm v u, he]
    exact weighted_log_square_le_of_le hv h hg hδ hδ'

end UniqueCFT.Observation
end
