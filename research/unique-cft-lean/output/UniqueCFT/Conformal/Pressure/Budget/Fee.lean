module

public import UniqueCFT.Conformal.Pressure.Budget.FixedCheap
public import UniqueCFT.Conformal.Pressure.Budget.Radii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed proportion of the rail width works simultaneously for
almost every starting radius. Consequently the resulting rate has a
single measurable representative with an explicit integral bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open MeasureTheory Set Real Selection.FiniteArm

def factor : ℝ := W 1/24

theorem factor_pos : 0 < factor := div_pos (W_pos one_pos) (by norm_num)

theorem factor_mem : factor ∈ Ioo (W 1/32) (W 1/16) := by
  have h := W_pos one_pos
  unfold factor
  constructor <;> linarith only [h]

def feeAt (F : ℝ → ℝ) (κ ρ : ℝ) := weight * (17 * F (log (κ*ρ)))

def fees (F : ℝ → ℝ) : ℝ → ℝ := feeAt F factor

variable {F : ℝ → ℝ} {α B : ℝ}

theorem feeAt_nonneg (h : ∀ s, 0 ≤ F s) (κ ρ : ℝ) : 0 ≤ feeAt F κ ρ :=
  mul_nonneg weight_pos.le (mul_nonneg (by norm_num) (h _))

theorem fees_log (F : ℝ → ℝ) (s : ℝ) :
    fees F (exp s) = (weight*17) * shifted F factor s := by
  rw [fees,feeAt,shifted,log_mul factor_pos.ne' (exp_pos s).ne',log_exp,mul_assoc]

theorem fees_budget (h : Selection.FiniteArm.Budget α B F) :
    Selection.FiniteArm.Budget α ((weight*17) * (shiftCost α factor * B))
      (fun s => fees F (exp s)) := by
  have hs := h.shift factor
  simp_rw [fees_log]
  have hw := weight_pos
  exact (hs.mean.scale (by positivity : 0 ≤ weight*17)).budget h.positive
    (measurable_const.mul hs.measurable)
    (fun s => mul_nonneg (by positivity) (hs.nonneg s))

end UniqueCFT.Entropy.Pressure.Budget
end
