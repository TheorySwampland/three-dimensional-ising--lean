module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith

/-! Additivity of first derivatives from a three-coefficient estimate.
Subtract the imaginary defect from its real majorant. The resulting
real function attains its minimum at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open Complex
open scoped Real

/-- A defect controlled by the two real losses cannot carry a nonzero
first-order imaginary term. -/
theorem derivative_add {f g h : ℝ → ℂ} {a b c : ℝ}
    (hf : HasDerivAt f (I * ((a / (2 * π) : ℝ) : ℂ)) 0)
    (hg : HasDerivAt g (I * ((b / (2 * π) : ℝ) : ℂ)) 0)
    (hh : HasDerivAt h (I * ((c / (2 * π) : ℝ) : ℂ)) 0)
    (h₀ : f 0 = 1) (h₁ : g 0 = 1) (h₂ : h 0 = 1)
    (he : ∀ t, ‖h t - f t - g t + 1‖ ≤ 2 - (f t).re - (g t).re) : c = a + b := by
  let F (t : ℝ) := 2 - (f t).re - (g t).re - (h t - f t - g t + 1).im
  have hm : IsLocalMin F 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    change F 0 ≤ F t
    have hz : F 0 = 0 := by simp [F, h₀, h₁, h₂]; norm_num
    rw [hz]
    exact sub_nonneg.mpr ((im_le_norm _).trans (he t))
  have hfr := reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  have hgr := reCLM.hasFDerivAt.comp_hasDerivAt 0 hg
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt 0 (((hh.sub hf).sub hg).add_const 1)
  have hd := hm.hasDerivAt_eq_zero (((hfr.const_sub 2).sub hgr).sub hi)
  simp only [reCLM_apply, imCLM_apply, I_mul_re, I_mul_im, ofReal_im, ofReal_re,
    sub_im, neg_zero, sub_zero, zero_sub, neg_eq_zero] at hd
  have hp : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  apply (div_left_inj₀ hp.ne').mp
  rw [add_div]
  linarith

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
