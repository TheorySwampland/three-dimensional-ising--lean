module

public import UniqueCFT.Lattice.Report.Regular
public import UniqueCFT.Lattice.Report.Softmax
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The finite quadrature produces a softmax rule. The common quadratic
term cancels. Hence the letters are real analytic with a global
Lipschitz constant determined solely by the finite list of nodes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory ProbabilityTheory Observation
open scoped NNReal RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] (q : SimpleFunc E E)

abbrev Label := ↥(nodes (stdGaussian E) q)

def term (x : E) (z : Label q) : ℝ :=
  (weights (stdGaussian E) q).mass z * Real.exp ⟪z.val, x⟫

theorem term_pos (x : E) (z : Label q) : 0 < term q x z :=
  mul_pos (Law.positive _ _) (Real.exp_pos _)

theorem term_sum_pos (x : E) : 0 < ∑ z, term q x z := by
  have : Nonempty (Label q) := (weights (stdGaussian E) q).nonempty
  exact Finset.sum_pos (fun _ _ => term_pos _ _ _) Finset.univ_nonempty

theorem rule_softmax (x : E) (z : Label q) :
    (rule q x).mass z = term q x z / ∑ y, term q x y := by
  have he (y : Label q) : (weights (stdGaussian E) q).mass y * Gaussian.kernel x y.val =
      term q x y / Real.exp (‖x‖^2 / 2) := by
    rw [Gaussian.kernel, Real.exp_sub, real_inner_comm, ← mul_div_assoc]
    rfl
  simp only [rule, Law.tilt, Law.mean, he, ← Finset.sum_div,
    div_div_div_cancel_right₀ (Real.exp_pos _).ne']

theorem analytic_rule (z : Label q) (x : E) :
    AnalyticAt ℝ (fun y => (rule q y).mass z) x := by
  have hs (w : Label q) : AnalyticAt ℝ (fun y => term q y w) x :=
    (analyticAt_const (v := (weights (stdGaussian E) q).mass w)).mul
      (((innerSL ℝ w.val : E →L[ℝ] ℝ).analyticAt x).rexp)
  simp_rw [rule_softmax]
  exact (hs z).div (Finset.analyticAt_fun_sum _ (fun w _ => hs w)) (term_sum_pos q x).ne'

def size : ℝ≥0 := ∑ z : Label q, ‖z.val‖₊

theorem term_ratio (x y : E) (z : Label q) :
    term q x z ≤ Real.exp (size q * dist x y) * term q y z := by
  have hz : ‖z.val‖ ≤ (size q : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := fun u : Label q => ‖u.val‖₊)
      (fun _ _ => bot_le) (Finset.mem_univ z))
  rw [term, term, mul_left_comm (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Law.positive _ _).le
  rw [Real.exp_le_exp, ← sub_le_iff_le_add, ← inner_sub_right, dist_eq_norm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

theorem rule_ratio (x y : E) (z : Label q) :
    (rule q x).mass z ≤ Real.exp (2 * (size q : ℝ) * dist x y) * (rule q y).mass z := by
  have hs : (∑ w, term q y w) ≤ Real.exp (size q * dist x y) * ∑ w, term q x w := by
    rw [dist_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => term_ratio _ _ _ _
  rw [rule_softmax, rule_softmax, ← mul_div_assoc,
    div_le_div_iff₀ (term_sum_pos _ _) (term_sum_pos _ _),
    mul_assoc (2 : ℝ), two_mul, Real.exp_add]
  exact (mul_le_mul (term_ratio q x y z) hs (term_sum_pos _ _).le
    (mul_pos (Real.exp_pos _) (term_pos _ _ _)).le).trans_eq (by ring)

private theorem mass_difference (x y : E) (z : Label q) :
    (rule q x).mass z - (rule q y).mass z ≤ 2 * (size q : ℝ) * dist x y := by
  let d := 2 * (size q : ℝ) * dist x y
  have hd : 0 ≤ d := by unfold d; positivity
  have h := mul_le_mul_of_nonneg_left (rule_ratio q x y z) (Real.exp_pos (-d)).le
  have he : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change _ ≤ Real.exp (-d) * (Real.exp d * _) at h
  rw [← mul_assoc, he, one_mul] at h
  have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) ((rule q x).positive z).le
  exact (show (rule q x).mass z - (rule q y).mass z ≤ d * (rule q x).mass z by
    linarith only [h, hx]).trans (mul_le_of_le_one_right hd ((rule q x).le_one z))

theorem regular_rule (z : Label q) : RegularScalar (fun x => (rule q x).mass z) := by
  refine ⟨⟨2 * size q, LipschitzWith.of_dist_le_mul ?_⟩, analytic_rule q z⟩
  intro x y
  rw [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
  exact abs_sub_le_iff.mpr ⟨mass_difference _ _ _ _, by rw [dist_comm]; exact mass_difference _ _ _ _⟩

end UniqueCFT.Report.Quadrature
end
