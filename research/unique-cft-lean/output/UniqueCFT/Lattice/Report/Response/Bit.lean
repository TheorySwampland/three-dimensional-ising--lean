module

public import UniqueCFT.Lattice.Report.Response.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The response bit is strictly positive on both output letters for
every input. Its two probabilities are analytic and Lipschitz. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open scoped NNReal

/-- A binary test with conditional mean given by the profile. -/
def bit (x : ℝ) : Law Bool where
  mass b := if b then (1 + profile x) / 2 else (1 - profile x) / 2
  positive b := by
    split <;> linarith [(abs_le.mp (profile_bound x)).1, (abs_le.mp (profile_bound x)).2]
  total := by simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; ring

theorem bit_mass (x : ℝ) (b : Bool) : 1/4 ≤ (bit x).mass b := by
  simp only [bit]
  split <;> linarith [(abs_le.mp (profile_bound x)).1, (abs_le.mp (profile_bound x)).2]

@[simp] theorem bit_flip (x : ℝ) (b : Bool) : (bit (-x)).mass (!b) = (bit x).mass b := by
  cases b <;> simp [bit, sub_eq_add_neg]

@[simp] theorem bit_mean (x : ℝ) :
    (bit x).mean (fun b => if b then 1 else -1) = profile x := by
  simp only [Law.mean, Fintype.sum_bool, bit, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem bit_mass_dist (x y : ℝ) (b : Bool) :
    dist ((bit x).mass b) ((bit y).mass b) ≤ dist x y := by
  have hh := profile_lipschitz.dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at hh
  apply le_trans _ hh
  rw [Real.dist_eq, Real.dist_eq]
  cases b
  · change |(1 - profile x) / 2 - (1 - profile y) / 2| ≤ _
    rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_sub_comm]
    exact half_le_self (abs_nonneg _)
  · change |(1 + profile x) / 2 - (1 + profile y) / 2| ≤ _
    rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact half_le_self (abs_nonneg _)

/-- The small gain is fixed over the whole limiting family of meshes. -/
def kernel (t : ℝ) (z : Unit → ℝ) : Law Bool := bit (t * z ())

theorem kernel_lipschitz (t : ℝ) (b : Bool) :
    LipschitzWith ‖t‖₊ (fun z => (kernel t z).mass b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (bit_mass_dist (t * x ()) (t * y ()) b).trans ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y ()) (abs_nonneg _)

theorem kernel_continuous (t : ℝ) (b : Bool) : Continuous (fun z => (kernel t z).mass b) :=
  (kernel_lipschitz t b).continuous

theorem kernel_analytic (t : ℝ) (b : Bool) (z : Unit → ℝ) :
    AnalyticAt ℝ (fun w => (kernel t w).mass b) z := by
  have he : AnalyticAt ℝ (fun w : Unit → ℝ => w ()) z :=
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).analyticAt z
  have hu : AnalyticAt ℝ (fun w => t * w ()) z := (analyticAt_const (v := t)).mul he
  have hp : AnalyticAt ℝ (fun w => profile (t * w ())) z :=
    hu.div ((analyticAt_const (v := (1 : ℝ))).add (hu.pow 2))
      (by change (1 : ℝ) + (t * z ())^2 ≠ 0; positivity)
  have h₁ : AnalyticAt ℝ (fun _ : Unit → ℝ => (1 : ℝ)) z := analyticAt_const
  have h₂ : AnalyticAt ℝ (fun _ : Unit → ℝ => (2 : ℝ)) z := analyticAt_const
  cases b
  · exact (h₁.sub hp).div h₂ (by norm_num)
  · exact (h₁.add hp).div h₂ (by norm_num)

end UniqueCFT.Report.Response
end
