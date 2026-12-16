module

public import UniqueCFT.Conformal.Deformation.Map
import UniqueCFT.Analysis.HarmonicProfile

/-! Stability of the orthogonal frame. The dot product has norm at most
three in the sup norm, while an orthogonal map has norm at most √3. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation

variable {b c x : Point 2} {R : ℝ}

theorem frame_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (v : Point 2) :
    ‖(localFrame b x).mulVec v‖ ≤ 2 * ‖v‖ := by
  apply (norm_le_euclidean_radius _).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq, sqLength, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, localFrame_orthogonal (denom_pos hx hb), Matrix.one_mulVec]
  exact (le_abs_self _).trans ((sqLength_abs_le v).trans (by nlinarith [sq_nonneg ‖v‖]))

theorem rank_sub_le (a b c d v : Point 2) :
    ‖(2 * (a ⬝ᵥ v)) • b - (2 * (c ⬝ᵥ v)) • d‖ ≤
      6 * ‖a - c‖ * ‖v‖ * ‖b‖ + 6 * ‖c‖ * ‖v‖ * ‖b - d‖ := by
  apply (norm_smul_sub_le _ _ _ _).trans
  rw [← mul_sub, ← sub_dotProduct, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dot_le (a - c) v) (by norm_num :
      (0 : ℝ) ≤ 2)) (norm_nonneg b))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dot_le c v) (by norm_num :
      (0 : ℝ) ≤ 2)) (norm_nonneg (b - d)))).trans_eq ?_
  ring

theorem frame_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) (v : Point 2) :
    ‖(localFrame b x).mulVec v - (localFrame c x).mulVec v‖ ≤
      108 * R * ‖b - c‖ * ‖v‖ := by
  have hr := (norm_nonneg _).trans hx
  rw [localFrame_mulVec, localFrame_mulVec, ← sub_add_sub_comm, sub_sub_sub_cancel_left]
  apply (norm_add_le _ _).trans
  have h1 : ‖(2 * (x ⬝ᵥ v)) • c - (2 * (x ⬝ᵥ v)) • b‖ ≤
      6 * R * ‖v‖ * ‖b - c‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_sub_rev c b]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dot_le _ _) (by norm_num : (0 : ℝ) ≤ 2))
        (norm_nonneg _)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    norm_num
    gcongr
  apply (add_le_add h1 (rank_sub_le _ _ _ _ _)).trans
  calc
    _ ≤ 6 * R * ‖v‖ * ‖b - c‖ +
          (6 * (2 * ‖b - c‖) * ‖v‖ * (4 * R) +
            6 * (2 * ‖c‖) * ‖v‖ * (70 * R ^ 2 * ‖b - c‖)) := by
      have h1' := coeff_sub_le hx hb hc
      have h2' := map_le hx hb
      have h3' := coeff_le hx hc
      have h4' := map_sub_le hx hb hc
      gcongr
    _ ≤ _ := by
      have hp : 0 ≤ R * ‖b - c‖ * ‖v‖ := by positivity
      linarith only [hp, mul_le_mul_of_nonneg_right hc hp]

end UniqueCFT.Observation.Deformation
end
