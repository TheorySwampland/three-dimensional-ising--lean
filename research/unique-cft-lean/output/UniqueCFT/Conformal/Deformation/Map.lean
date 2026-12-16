module

public import UniqueCFT.Conformal.Deformation.Basic

/-! Quantitative dependence of a special conformal map on its parameter.
The displacement carries two powers of the physical radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

variable {b c x z : Point 2} {R : ℝ}

theorem numerator_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖x - sqLength x • b‖ ≤ 2 * R := by
  have hr := (norm_nonneg _).trans hx
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  have hl := mul_le_mul_of_nonneg_right ((sqLength_abs_le x).trans
    (show 3 * ‖x‖ ^ 2 ≤ 3 * R ^ 2 by gcongr)) (norm_nonneg b)
  linarith only [hl, hx, hr, mul_le_mul_of_nonneg_right hb hr]

theorem map_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖specialMap b x‖ ≤ 4 * R := by
  rw [specialMap, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (inv_denom_le hx hb) (numerator_le hx hb)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem numerator_sub_le (hx : ‖x‖ ≤ R) (b c : Point 2) :
    ‖(x - sqLength x • b) - (x - sqLength x • c)‖ ≤ 3 * R ^ 2 * ‖b - c‖ := by
  rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev c b]
  exact mul_le_mul_of_nonneg_right ((sqLength_abs_le _).trans (by gcongr)) (norm_nonneg _)

theorem map_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) :
    ‖specialMap b x - specialMap c x‖ ≤ 70 * R ^ 2 * ‖b - c‖ := by
  have hr := (norm_nonneg _).trans hx
  rw [specialMap, specialMap]
  apply (norm_smul_sub_le _ _ _ _).trans
  exact (add_le_add
    (mul_le_mul (inv_denom_sub_le hx hb hc) (numerator_le hx hb) (norm_nonneg _) (by positivity))
    (mul_le_mul (inv_denom_le hx hc) (numerator_sub_le hx b c) (norm_nonneg _)
      (by norm_num))).trans_eq (by ring)

theorem map_id_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖specialMap b x - x‖ ≤ 70 * R ^ 2 * ‖b‖ := by
  simpa only [show specialMap 0 x = x by simp [specialMap, specialDenom, sqLength],
    sub_zero] using map_sub_le hx hb (c := 0) (by simp)

theorem centered_map_sub_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) :
    ‖centeredMap z b x - centeredMap z c x‖ ≤ 70 * R ^ 2 * ‖b - c‖ := by
  rw [centeredMap, centeredMap, add_sub_add_left_eq_sub]
  exact map_sub_le hx hb hc

theorem centered_map_id_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖centeredMap z b x - x‖ ≤ 70 * R ^ 2 * ‖b‖ := by
  rw [centeredMap, show z + specialMap b (x - z) - x =
    specialMap b (x - z) - (x - z) by abel]
  exact map_id_le hx hb

/-- First-order denominator gradient coefficient. -/
theorem coeff_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖b - sqLength b • x‖ ≤ 2 * ‖b‖ :=
  numerator_le le_rfl (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hx (norm_nonneg b)).trans hb)

theorem coeff_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (hc : ‖c‖ * R ≤ 1 / 16) :
    ‖(b - sqLength b • x) - (c - sqLength c • x)‖ ≤ 2 * ‖b - c‖ := by
  rw [sub_sub_sub_comm, ← sub_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  have he := mul_le_mul (sqLength_sub_le b c) hx (norm_nonneg _) (by positivity)
  linarith only [he, mul_le_mul_of_nonneg_right (pair_small hb hc) (norm_nonneg (b - c)),
    norm_nonneg (b - c)]

end UniqueCFT.Observation.Deformation
end
