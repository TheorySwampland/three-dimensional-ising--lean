module

public import UniqueCFT.Conformal.Deformation.WeightFormula

/-! Quantitative C¹ estimates for the magnetic factor, with a Lipschitz
bound on its spatial derivative as the deformation parameter varies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

variable {b c x z : Point 2} {R Δ : ℝ}

private theorem product_difference (a b c d : ℝ) :
    |a * b - c * d| ≤ |a - c| * |b| + |c| * |b - d| := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])

private theorem weight_factor_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    |specialDenom b x ^ (-Δ) * (specialDenom b x)⁻¹| ≤ 4 := by
  rw [abs_mul, abs_of_pos (weight_pos hx hb _)]
  exact (mul_le_mul (weight_le hx hb hlo hhi) (inv_denom_le hx hb)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem weight_factor_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    |specialDenom b x ^ (-Δ) * (specialDenom b x)⁻¹ -
      specialDenom c x ^ (-Δ) * (specialDenom c x)⁻¹| ≤ 128 * R * ‖b - c‖ := by
  have hr := (norm_nonneg _).trans hx
  apply (product_difference _ _ _ _).trans
  rw [abs_of_pos (weight_pos hx hc _)]
  exact (add_le_add
    (mul_le_mul (weight_sub_le hx hb hc hlo hhi) (inv_denom_le hx hb)
      (abs_nonneg _) (by positivity))
    (mul_le_mul (weight_le hx hc hlo hhi) (inv_denom_sub_le hx hb hc)
      (abs_nonneg _) (by norm_num))).trans_eq (by ring)

private theorem coeff_dot_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (v : Point 2) :
    |(b - sqLength b • x) ⬝ᵥ v| ≤ 6 * ‖b‖ * ‖v‖ := by
  apply (dot_le _ _).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_le hx hb)
    (by norm_num : (0 : ℝ) ≤ 3)) (norm_nonneg _)).trans_eq ?_
  ring

private theorem coeff_dot_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) (v : Point 2) :
    |(b - sqLength b • x) ⬝ᵥ v - (c - sqLength c • x) ⬝ᵥ v| ≤ 6 * ‖b - c‖ * ‖v‖ := by
  rw [← sub_dotProduct]
  apply (dot_le _ _).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_sub_le hx hb hc)
    (by norm_num : (0 : ℝ) ≤ 3)) (norm_nonneg _)).trans_eq ?_
  ring

theorem weight_fderiv_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    ‖fderiv ℝ (fun y => specialDenom b y ^ (-Δ)) x‖ ≤ 48 * ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [weight_derivative_apply hx hb, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Δ), abs_mul]
  exact (mul_le_mul (show 2 * Δ ≤ 2 by linarith)
    (mul_le_mul (weight_factor_le hx hb hlo hhi) (coeff_dot_le hx hb v)
      (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans_eq (by ring)

theorem weight_fderiv_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    ‖fderiv ℝ (fun y => specialDenom b y ^ (-Δ)) x -
      fderiv ℝ (fun y => specialDenom c y ^ (-Δ)) x‖ ≤ 144 * ‖b - c‖ := by
  have hr := (norm_nonneg _).trans hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply, weight_derivative_apply hx hb, weight_derivative_apply hx hc,
    ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Δ)]
  apply (mul_le_mul (show 2 * Δ ≤ 2 by linarith) (product_difference _ _ _ _)
    (abs_nonneg _) (by norm_num)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (weight_factor_sub_le hx hb hc hlo hhi) (coeff_dot_le hx hb v)
      (abs_nonneg _) (by positivity))
    (mul_le_mul (weight_factor_le hx hc hlo hhi) (coeff_dot_sub_le hx hb hc v)
      (abs_nonneg _) (by norm_num))) (by norm_num)).trans
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg (b - c)) (norm_nonneg v))]

theorem centered_weight_fderiv_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    ‖fderiv ℝ (fun y => centeredDenom z b y ^ (-Δ)) x‖ ≤ 48 * ‖b‖ := by
  rw [centered_weight_fderiv hx hb]
  exact weight_fderiv_le hx hb hlo hhi

theorem centered_weight_fderiv_sub_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    ‖fderiv ℝ (fun y => centeredDenom z b y ^ (-Δ)) x -
      fderiv ℝ (fun y => centeredDenom z c y ^ (-Δ)) x‖ ≤ 144 * ‖b - c‖ := by
  rw [centered_weight_fderiv hx hb, centered_weight_fderiv hx hc]
  exact weight_fderiv_sub_le hx hb hc hlo hhi

end UniqueCFT.Observation.Deformation
end
