module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A decrease in the sum of the residuals pays for variation of both
factors in the edge charge, including the fractional power of the length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set

theorem fee_bound {β ε M v d a b : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) (he : 0 < ε)
    (hM : 0 < M) (hv : 0 < v) (hd : 0 < d)
    (ha : a ≤ -(M/4)*v) (hb : b ≤ β/100*M*d) :
    ε * (a + ((a*(β/4)*v^(β/4-1))*d^(β/4) + v^(β/4)*(b*(β/4)*d^(β/4-1)))) * d +
      ε*(v + v^(β/4)*d^(β/4))*b ≤ -(ε*M/16)*v*d := by
  obtain ⟨hβ₀,hβ₁⟩ := hβ
  have hv' : v * v^(β/4-1) = v^(β/4) := by
    rw [mul_comm, ← Real.rpow_add_one hv.ne', sub_add_cancel]
  have hd' : d * d^(β/4-1) = d^(β/4) := by
    rw [mul_comm, ← Real.rpow_add_one hd.ne', sub_add_cancel]
  have ha' := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ β/4*v^(β/4-1)*d^(β/4) by positivity)
  have hb' := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ v^(β/4)*(β/4)*d^(β/4-1) by positivity)
  have h : a + ((a*(β/4)*v^(β/4-1))*d^(β/4) + v^(β/4)*(b*(β/4)*d^(β/4-1))) ≤
      -(M/4)*v + M * (-(β/16) + β^2/400) * (v^(β/4)*d^(β/4)) := by
    linarith only [ha, ha', hb', congrArg (fun t => M*β*d^(β/4)*t) hv',
      congrArg (fun t => M*β^2*v^(β/4)*t) hd']
  have hr : -(β/16) + β^2/400 + β/100 ≤ 0 := by
    nlinarith only [hβ₀,hβ₁]
  have hs : -(1/4:ℝ) + β/100 ≤ -(1/16) := by linarith only [hβ₁]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h he.le) hd.le
  have h₂ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ε*(v+v^(β/4)*d^(β/4)) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ ε*M*d*(v^(β/4)*d^(β/4)) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hs (show 0 ≤ ε*M*v*d by positivity)
  linarith only [h₁,h₂,h₃,h₄]

end UniqueCFT.Rigidity.Chain.Tariff
end
