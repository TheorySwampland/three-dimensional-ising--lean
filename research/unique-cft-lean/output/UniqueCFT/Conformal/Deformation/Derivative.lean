module

public import UniqueCFT.Conformal.Deformation.Frame

/-! The differential of the physical map and of its centered chart.
The derivative in space loses one power of the working radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

variable {b c x z : Point 2} {R : ℝ}

theorem hasFDerivAt (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    HasFDerivAt (specialMap b) (specialDifferential b x) x :=
  hasFDerivAt_specialMap (denom_pos hx hb)

theorem centered_hasFDerivAt (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    HasFDerivAt (centeredMap z b) (specialDifferential b (x - z)) x := by
  have h := ((hasFDerivAt hx hb).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)).const_add z
  exact h

theorem derivative_apply (b x v : Point 2) :
    specialDifferential b x v = (specialDenom b x)⁻¹ • (localFrame b x).mulVec v := rfl

theorem derivative_zero (x : Point 2) :
    specialDifferential 0 x = ContinuousLinearMap.id ℝ (Point 2) := by
  ext v
  simp [derivative_apply, localFrame_mulVec, specialDenom, sqLength]

theorem derivative_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖specialDifferential b x‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [derivative_apply, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (inv_denom_le hx hb) (frame_le hx hb v)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem derivative_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) :
    ‖specialDifferential b x - specialDifferential c x‖ ≤ 300 * R * ‖b - c‖ := by
  have hr := (norm_nonneg _).trans hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply, derivative_apply, derivative_apply]
  apply (norm_smul_sub_le _ _ _ _).trans
  apply (add_le_add
    (mul_le_mul (inv_denom_sub_le hx hb hc) (frame_le hx hb v) (norm_nonneg _) (by positivity))
    (mul_le_mul (inv_denom_le hx hc) (frame_sub_le hx hb hc v) (norm_nonneg _) (by norm_num))).trans
  linarith only [show 0 ≤ R * ‖b - c‖ * ‖v‖ by positivity]

theorem derivative_id_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖specialDifferential b x - ContinuousLinearMap.id ℝ (Point 2)‖ ≤ 300 * R * ‖b‖ := by
  simpa only [derivative_zero, sub_zero] using derivative_sub_le hx hb (c := 0) (by simp)

theorem centered_derivative_sub_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) :
    ‖specialDifferential b (x - z) - specialDifferential c (x - z)‖ ≤
      300 * R * ‖b - c‖ :=
  derivative_sub_le hx hb hc

theorem centered_derivative_id_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖specialDifferential b (x - z) - ContinuousLinearMap.id ℝ (Point 2)‖ ≤ 300 * R * ‖b‖ :=
  derivative_id_le hx hb

end UniqueCFT.Observation.Deformation
end
