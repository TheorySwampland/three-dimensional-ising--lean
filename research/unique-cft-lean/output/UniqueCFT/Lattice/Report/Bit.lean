module

public import UniqueCFT.Lattice.Report.Score
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A binary calibration instrument. Its probability is even in the
signal. A lower bound on the second moment and an upper bound on the
fourth give a uniform positive response to logarithmic gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Real

namespace Bit

def probability (x : ℝ) : ℝ := 1 / 2 - exp (-(x ^ 2)) / 4

def response (x : ℝ) : ℝ := x ^ 2 * exp (-(x ^ 2)) / 2

theorem probability_bounds (x : ℝ) : 1 / 4 ≤ probability x ∧ probability x ≤ 1 / 2 := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
  unfold probability
  constructor <;> linarith only [he, exp_pos (-(x ^ 2))]

theorem probability_even (x : ℝ) : probability (-x) = probability x := by
  rw [probability, probability, neg_sq]

/-- One independent auxiliary bit, with a uniform floor on both outcomes. -/
def law (x : ℝ) : Law Bool where
  mass b := if b then probability x else 1 - probability x
  positive b := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linarith only [(probability_bounds x).1, (probability_bounds x).2]
  total := by simp

theorem floor (x : ℝ) (b : Bool) : 1 / 4 ≤ (law x).mass b := by
  cases b
  · change 1 / 4 ≤ 1 - probability x
    linarith only [(probability_bounds x).2]
  · exact (probability_bounds x).1

theorem hasDerivAt_gain (x t : ℝ) :
    HasDerivAt (fun u => probability (exp u * x)) (response (exp t * x)) t := by
  have h := (((((Real.hasDerivAt_exp t).mul_const x).pow 2).neg).exp.div_const 4).const_sub
    (1 / 2 : ℝ)
  convert h using 1
  · rfl
  unfold response
  simp only [Pi.neg_apply, Pi.pow_apply]
  push_cast
  ring

theorem response_bounds (x : ℝ) : 0 ≤ response x ∧ response x ≤ 1 / 2 := by
  refine ⟨by unfold response; positivity, ?_⟩
  rw [response, exp_neg, ← div_eq_mul_inv]
  have h : x ^ 2 / exp (x ^ 2) ≤ 1 :=
    (div_le_one (exp_pos _)).mpr (by linarith only [add_one_le_exp (x ^ 2)])
  linarith only [h]

/-- Truncate the positive response by a quartic polynomial. This
avoids choosing a probability threshold for a local nonzero event. -/
theorem response_lower (x : ℝ) {R : ℝ} (hr : 0 < R) :
    exp (-R) / 2 * (x ^ 2 - x ^ 4 / R) ≤ response x := by
  rcases le_total (x ^ 2) R with h | h
  · have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) (sq_nonneg x)
    unfold response
    linarith only [he, mul_nonneg (exp_pos (-R)).le (div_nonneg (by positivity : 0 ≤ x ^ 4) hr.le)]
  · have hle : x ^ 2 ≤ x ^ 4 / R := by
      rw [le_div_iff₀ hr]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)).trans
      (response_bounds x).1

variable {A : Type*} [Fintype A]

/-- This applies directly to the finite law of all fine reports after
conditioning on the specified exterior coarse records. -/
theorem mean_response_lower (p : Law A) (V : A → ℝ) {R : ℝ} (hr : 0 < R) :
    exp (-R) / 2 * (p.mean (fun a => V a ^ 2) - p.mean (fun a => V a ^ 4) / R) ≤
      p.mean (fun a => response (V a)) := by
  have h := p.mean_mono (fun a => response_lower (V a) hr)
  rw [p.mean_const_mul, p.mean_sub] at h
  simpa only [div_eq_mul_inv, Law.mean_mul_const] using h

/-- The response at unit variance is at least a fixed positive number
under a Wick fourth-moment bound. -/
theorem mean_response_wick (p : Law A) (V : A → ℝ)
    (h₂ : 1 ≤ p.mean (fun a => V a ^ 2)) (h₄ : p.mean (fun a => V a ^ 4) ≤ 3) :
    exp (-6) / 4 ≤ p.mean (fun a => response (V a)) := by
  refine le_trans ?_ (mean_response_lower p V (R := 6) (by norm_num))
  have h : (1 : ℝ) / 2 ≤ p.mean (fun a => V a ^ 2) - p.mean (fun a => V a ^ 4) / 6 := by
    linarith only [h₂, h₄]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (-6)).le]

end Bit
end UniqueCFT.Report
end
