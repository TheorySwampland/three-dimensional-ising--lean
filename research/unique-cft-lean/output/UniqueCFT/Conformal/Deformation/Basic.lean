module

public import UniqueCFT.Conformal.ObservationBoundJacobian
public import UniqueCFT.Observation.MaskMirror
import Mathlib.Tactic.Linarith

/-! Elementary estimates for the special conformal denominator. The
ambient norm is the coordinate supremum norm of the observation cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation

variable {b c x : Point 2} {R : ℝ}

theorem dot_le (x y : Point 2) : |x ⬝ᵥ y| ≤ 3 * ‖x‖ * ‖y‖ := by
  calc
    _ ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ‖x‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem sqLength_abs_le (x : Point 2) : |sqLength x| ≤ 3 * ‖x‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact dot_le x x

theorem sqLength_sub_le (b c : Point 2) :
    |sqLength b - sqLength c| ≤ 3 * (‖b‖ + ‖c‖) * ‖b - c‖ := by
  have he : sqLength b - sqLength c = (b + c) ⬝ᵥ (b - c) := by
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm c b]
    unfold sqLength
    ring
  rw [he]
  exact (dot_le _ _).trans (by gcongr; exact norm_add_le _ _)

theorem norm_smul_sub_le (a b : ℝ) (x y : Point 2) :
    ‖a • x - b • y‖ ≤ |a - b| * ‖x‖ + |b| * ‖x - y‖ := by
  rw [show a • x - b • y = (a - b) • x + b • (x - y) by
    rw [sub_smul, smul_sub]; abel]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])

theorem pair_small (hb : ‖b‖ * R ≤ 1 / 16) (hc : ‖c‖ * R ≤ 1 / 16) :
    (‖b‖ + ‖c‖) * R ≤ 1 / 8 := by linarith

theorem denom_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (hc : ‖c‖ * R ≤ 1 / 16) :
    |specialDenom b x - specialDenom c x| ≤ 8 * R * ‖b - c‖ := by
  have hr := (norm_nonneg x).trans hx
  have he : specialDenom b x - specialDenom c x =
      (sqLength b - sqLength c) * sqLength x - 2 * ((b - c) ⬝ᵥ x) := by
    rw [specialDenom, specialDenom, sub_dotProduct]
    ring
  rw [he]
  calc
    _ ≤ |(sqLength b - sqLength c) * sqLength x| + |2 * ((b - c) ⬝ᵥ x)| := abs_sub _ _
    _ ≤ 3 * (‖b‖ + ‖c‖) * ‖b - c‖ * (3 * R ^ 2) + 2 * (3 * ‖b - c‖ * R) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add
        (mul_le_mul (sqLength_sub_le b c) ((sqLength_abs_le x).trans (by gcongr))
          (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left ((dot_le _ _).trans (by gcongr)) (by norm_num))
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_right (pair_small hb hc)
        (mul_nonneg hr (norm_nonneg (b - c)))
      linarith only [hp, mul_nonneg hr (norm_nonneg (b - c))]

theorem denom_range (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    1 / 2 ≤ specialDenom b x ∧ specialDenom b x ≤ 3 / 2 := by
  have h := denom_sub_le hx hb (c := 0) (by simp)
  rw [sub_zero, show specialDenom 0 x = 1 by simp [specialDenom, sqLength]] at h
  constructor <;> linarith only [hb, (abs_le.mp h).1, (abs_le.mp h).2]

theorem denom_pos (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) : 0 < specialDenom b x :=
  lt_of_lt_of_le (by norm_num) (denom_range hx hb).1

theorem inv_denom_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    |(specialDenom b x)⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.mpr (denom_pos hx hb)), inv_le_iff_one_le_mul₀ (denom_pos hx hb)]
  linarith [(denom_range hx hb).1]

theorem inv_denom_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) :
    |(specialDenom b x)⁻¹ - (specialDenom c x)⁻¹| ≤ 32 * R * ‖b - c‖ := by
  have hp := denom_pos hx hb
  have hq := denom_pos hx hc
  have hr := (norm_nonneg x).trans hx
  have he : (specialDenom b x)⁻¹ - (specialDenom c x)⁻¹ =
      (specialDenom b x)⁻¹ * (specialDenom c x)⁻¹ * (specialDenom c x - specialDenom b x) := by
    field_simp
  rw [he, abs_mul, abs_mul, abs_sub_comm (specialDenom c x)]
  refine (mul_le_mul (mul_le_mul (inv_denom_le hx hb) (inv_denom_le hx hc)
    (abs_nonneg _) (by norm_num)) (denom_sub_le hx hb hc) (abs_nonneg _) (by norm_num)).trans_eq ?_
  ring

end UniqueCFT.Observation.Deformation
end
