module

public import UniqueCFT.Geometry.Roll.ForwardGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Folding along the real diameter lets each of the two end
neighborhoods of a cut have its own tangent direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Real Set

def bent (η : ℝ) (z : ℂ) := √(1-η^2)*z.re + η*|z.im|

variable {η : ℝ}

theorem bent_norm (hη : |η| ≤ 1/8) :
    (√(1-η^2))^2 + η^2 = 1 ∧ 3/4 ≤ √(1-η^2) ∧ √(1-η^2) ≤ 1 := by
  have hb := pow_le_pow_left₀ (abs_nonneg η) hη 2
  rw [sq_abs] at hb
  have he := Real.sq_sqrt (by linarith only [hb] : 0 ≤ 1-η^2)
  refine ⟨by linarith only [he],?_,?_⟩
  · apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3/4) (Real.sqrt_nonneg _)).mp
    linarith only [he,hb]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
  linarith only [he,sq_nonneg η]

theorem bent_dist (hη : |η| ≤ 1/8) (z w : ℂ) :
    |bent η z - bent η w| ≤ dist z w := by
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  have he := (bent_norm hη).1
  have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub z.im w.im) 2
  rw [sq_abs,sq_abs] at hi
  let x := z.re-w.re
  let y := |z.im|-|w.im|
  have hf : (bent η z-bent η w)^2 ≤ x^2+y^2 := by
    have hu : bent η z - bent η w = √(1-η^2)*x + η*y := by
      simp only [bent,x,y]
      ring
    rw [hu]
    linear_combination (x^2+y^2)*he + (neg_nonpos.mpr (sq_nonneg (η*x-√(1-η^2)*y)))
  simp only [x,y] at hf
  linarith only [hf,hi]

end UniqueCFT.Geometry.Roll
end
