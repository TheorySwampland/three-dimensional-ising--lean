module

public import UniqueCFT.Analysis.Normal.Estimate
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric bounds on all Taylor coefficients at a point. The
inner balls used for the successive Schwarz estimates have equal
radial gaps, chosen separately at each derivative order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x : E} {r M : ℝ} {f : E → F}

theorem iterated_bound (hd : AnalyticOnNhd ℂ f (ball x r))
    (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) {a : ℝ} (ha : 0 < a) (n : ℕ)
    {z : E} (hz : dist z x + n*a < r) :
    ‖iteratedFDeriv ℂ n f z‖ ≤ (2/a)^n * M := by
  induction n generalizing z with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact hb z (mem_ball.mpr (by simpa only [Nat.cast_zero,zero_mul,add_zero] using hz))
  | succ n ih =>
    have h (y) (hy : y ∈ ball z a) : dist y x + n*a < r := by
      rw [Nat.cast_succ] at hz
      linarith only [dist_triangle y z x,mem_ball.mp hy,hz]
    have hs : ball z a ⊆ ball x r :=
      fun y hy => mem_ball.mpr ((le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) ha.le)).trans_lt (h y hy))
    rw [← norm_fderiv_iteratedFDeriv]
    exact (derivative_bound ha ((hd.iteratedFDeriv n).differentiableOn.mono hs)
      (fun y hy => ih (h y hy))).trans_eq (by rw [pow_succ]; ring)

def coefficients (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (Nat.factorial n : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

theorem coefficient_bound (hr : 0 < r) (hd : AnalyticOnNhd ℂ f (ball x r))
    (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖coefficients f x n‖ ≤ (4*Real.exp 1/r)^n * M := by
  have hM := (norm_nonneg _).trans (hb x (mem_ball_self hr))
  rcases eq_or_ne n 0 with rfl|hn
  · simpa [coefficients] using hb x (mem_ball_self hr)
  have hn' : 0 < (n:ℝ) := by positivity
  let a : ℝ := r/(2*n)
  have ha : 0 < a := by unfold a; positivity
  have hc : dist x x + n*a < r := by
    rw [dist_self,zero_add,show n*a = r/2 by unfold a; field_simp]
    exact half_lt_self hr
  have ht := Real.pow_div_factorial_le_exp (n:ℝ) hn'.le n
  rw [show Real.exp (n:ℝ) = Real.exp 1 ^ n by rw [← Real.exp_natCast_mul,mul_one]] at ht
  rw [coefficients,norm_smul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (iterated_bound hd hb ha n hc)
    (by positivity : 0 ≤ (Nat.factorial n : ℝ)⁻¹)).trans ?_
  rw [show 2/a = 4/r*n by unfold a; field_simp; norm_num,
    show 4*Real.exp 1/r = 4/r*Real.exp 1 by ring,mul_pow,mul_pow]
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (pow_nonneg (show 0 ≤ 4/r by positivity) n)) hM)
  ring

end UniqueCFT.NormalFamily
end
