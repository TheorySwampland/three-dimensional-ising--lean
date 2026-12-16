module

public import UniqueCFT.Entropy.Isolated.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of the isolated-window bound along a geometric sequence

Increasing the initial radius by a factor of four removes one term
from the tail and divides the remaining series by two. The period is
kept fixed. In particular, the limiting argument needs no choice of
a largest radius depending on the opening depth.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Filter
open scoped Topology

variable {R L : ℝ} {g : ℝ → ℝ}

def seriesCost (R L : ℝ) (g : ℝ → ℝ) :=
  L * g R + ∑' j, stepCost R L g j

theorem stepCost_shift (R L : ℝ) (g : ℝ → ℝ) (n j : ℕ) :
    stepCost (4^n*R) L g j = (1/2:ℝ)^n * stepCost R L g (j+n) := by
  rw [stepCost,stepCost,pow_add,pow_add,mul_assoc ((4:ℝ)^j),one_div,inv_pow]
  field_simp

theorem seriesCost_shift (R L : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    seriesCost (4^n*R) L g = (1/2:ℝ)^n *
      (stepCost R L g n / 2 + ∑' j, stepCost R L g (j+n)) := by
  rw [seriesCost,mul_add]
  simp_rw [stepCost_shift,tsum_mul_left]
  congr 1
  rw [stepCost,one_div,inv_pow]
  field_simp

theorem tendsto_seriesCost (h : Summable (stepCost R L g)) :
    Tendsto (fun n : ℕ => seriesCost (4^n*R) L g) atTop (𝓝 0) := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  have ht := (h.tendsto_atTop_zero.div_const 2).add (tendsto_sum_nat_add (stepCost R L g))
  simpa only [seriesCost_shift,zero_div,zero_add,zero_mul] using hz.mul ht

end UniqueCFT.Entropy.Isolated
end
