module

public import UniqueCFT.Lattice.Report.Law
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded odd analytic response. The rational profile has an
explicit quadratic approximation error and global Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open scoped NNReal

def profile (x : ℝ) : ℝ := x / (1 + x^2)

@[simp] theorem profile_neg (x : ℝ) : profile (-x) = -profile x := by
  rw [profile, profile, neg_sq, neg_div]

theorem profile_bound (x : ℝ) : |profile x| ≤ 1/2 := by
  rw [profile, abs_div, abs_of_pos (by positivity : 0 < 1 + x^2), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem profile_error (x : ℝ) : |x - profile x| ≤ x^2 / 2 := by
  have h : x - profile x = x^2 * profile x := by
    unfold profile
    field_simp
    ring
  rw [h, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (profile_bound x) (sq_nonneg _)).trans_eq (by ring)

theorem profile_lipschitz : LipschitzWith 1 profile := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : profile x - profile y =
      (x-y) * ((1-x*y) / ((1+x^2)*(1+y^2))) := by
    unfold profile
    field_simp
    ring
  have hr : |(1-x*y) / ((1+x^2)*(1+y^2))| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2)), div_le_iff₀ (by positivity),
      one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (x+y), sq_nonneg (x*y)]
  rw [Real.dist_eq, Real.dist_eq, h, abs_mul, NNReal.coe_one, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hr

end UniqueCFT.Report.Response
end
