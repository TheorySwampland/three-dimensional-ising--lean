module

public import NonzeroQFT.InsertionAnalyticDerivative
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Ring

/-! Pairing the insertion exponential with a deficiency vector. -/

public section

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A scalar pairing that follows a geometric recurrence sums to the scalar exponential. -/
theorem insertionAnalyticVector_inner_exponential (v : ℕ → H) (y : H) (c z : ℂ)
    (hrec : ∀ n : ℕ, inner ℂ y (v (n + 1)) = c * inner ℂ y (v n))
    (hs : Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • v n‖)) :
    inner ℂ y (insertionAnalyticVector v 0 z) = Complex.exp (z * c) * inner ℂ y (v 0) := by
  have hcoeff (n : ℕ) : inner ℂ y (v n) = c ^ n * inner ℂ y (v 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [hrec n, ih, pow_succ', mul_assoc]
  change (innerSL ℂ y) (∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • v n) = _
  rw [ContinuousLinearMap.map_tsum _ hs.of_norm]
  calc
    _ = ∑' n : ℕ, ((z * c) ^ n / (n.factorial : ℂ)) * inner ℂ y (v 0) := by
      apply tsum_congr
      intro n
      rw [innerSL_apply_apply, inner_smul_right, hcoeff n, mul_pow]
      ring
    _ = _ := by rw [tsum_mul_right, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

/-- A deficiency pairing vanishes when the insertion exponential has constant norm on
the imaginary axis. The two signs use opposite directions on that axis. -/
theorem insertionAnalytic_inner_eq_zero (v : ℕ → H) (y : H) (c : ℂ)
    (hc : c = Complex.I ∨ c = -Complex.I)
    (hrec : ∀ n : ℕ, inner ℂ y (v (n + 1)) = c * inner ℂ y (v n))
    (hs : ∀ z : ℂ, Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • v n‖))
    (hnorm : ∀ t : ℝ, ‖insertionAnalyticVector v 0 ((t : ℂ) * Complex.I)‖ = ‖v 0‖) :
    inner ℂ y (v 0) = 0 := by
  have hbound (t : ℝ) :
      ‖Complex.exp (((t : ℂ) * Complex.I) * c) * inner ℂ y (v 0)‖ ≤ ‖y‖ * ‖v 0‖ := by
    rw [← insertionAnalyticVector_inner_exponential v y c _ hrec (hs _), ← hnorm t]
    exact norm_inner_le_norm y _
  have hreal (t : ℝ) : Real.exp t * ‖inner ℂ y (v 0)‖ ≤ ‖y‖ * ‖v 0‖ := by
    rcases hc with rfl | rfl
    · have harg : (((-t : ℝ) : ℂ) * Complex.I) * Complex.I = (t : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I]
        simp
      simpa only [harg, norm_mul, Complex.norm_exp_ofReal] using hbound (-t)
    · have harg : ((t : ℂ) * Complex.I) * -Complex.I = (t : ℂ) := by
        rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
      simpa only [harg, norm_mul, Complex.norm_exp_ofReal] using hbound t
  by_contra hne
  have hpos : 0 < ‖inner ℂ y (v 0)‖ := norm_pos_iff.mpr hne
  let t := (‖y‖ * ‖v 0‖) / ‖inner ℂ y (v 0)‖
  have hle : Real.exp t ≤ t := (le_div_iff₀ hpos).2 (hreal t)
  exact ((lt_add_of_pos_right t zero_lt_one).trans_le (Real.add_one_le_exp t)).not_ge hle

end NonzeroQFT
