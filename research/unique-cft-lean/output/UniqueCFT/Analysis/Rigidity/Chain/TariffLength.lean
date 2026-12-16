module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Differentiate a nonzero edge along the two simultaneous
translations, then apply the product rule to its full fee. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {U : E → E} {v : E → ℝ} {β ε a b L : ℝ}

theorem length_derivative (h : 0 < ‖y-x‖)
    (hd : -L*‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫) :
    ∃ c, HasDerivAt (fun t : ℝ => ‖(y-t • U y)-(x-t • U x)‖) c 0 ∧ c ≤ L*‖y-x‖ := by
  have hv (z : E) : HasDerivAt (fun t : ℝ => z-t • U z) (-U z) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (U z)).const_sub z
  let f (t : ℝ) := (y-t • U y)-(x-t • U x)
  have hf : HasDerivAt f (-(U y-U x)) 0 := by
    rw [neg_sub,← neg_sub_neg (U y) (U x)]
    exact (hv y).sub (hv x)
  have h₀ : f 0 = y-x := by simp [f]
  have hs : ‖f 0‖^2 ≠ 0 := by rw [h₀]; positivity
  have hh := hf.norm_sq.sqrt hs
  simp only [Real.sqrt_sq (norm_nonneg _),h₀,inner_neg_right] at hh
  refine ⟨_,hh,?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2*‖y-x‖)).mpr
  linarith only [hd]

theorem fee_rule (hv : 0 < v x + v y) (hd : 0 < ‖y-x‖)
    (h₁ : HasDerivAt (fun t : ℝ => v (x-t • U x) + v (y-t • U y)) a 0)
    (h₂ : HasDerivAt (fun t : ℝ => ‖(y-t • U y)-(x-t • U x)‖) b 0) :
    let s := v x + v y
    let d := ‖y-x‖
    HasDerivAt (fun t : ℝ => fee β ε v (x-t • U x) (y-t • U y))
      (ε * (a + (a*(β/4)*s^(β/4-1)*d^(β/4) + s^(β/4)*(b*(β/4)*d^(β/4-1)))) * d +
        ε * (s + s^(β/4)*d^(β/4)) * b) 0 := by
  have h₃ := h₁.rpow_const (p := β/4) (.inl (by simpa using hv.ne'))
  have h₄ := h₂.rpow_const (p := β/4) (.inl (by simpa using hd.ne'))
  have h := ((h₁.add (h₃.mul h₄)).const_mul ε).mul h₂
  simp only [Pi.mul_apply,Pi.add_apply,zero_smul,sub_zero] at h
  exact h

end UniqueCFT.Rigidity.Chain.Tariff
end
