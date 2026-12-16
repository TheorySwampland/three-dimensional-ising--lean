module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single increase of the allowed increment radius pays an
additive error at the root mean square distance from the new point.
The extra term in the squared bound is supplied by the variance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

open Set Finset
open scoped RealInnerProductSpace

theorem reserve {D d B a q : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hB : D+a ≤ B) :
    D*d+a*Real.sqrt (d^2+q) ≤ Real.sqrt (B^2*d^2+(B^2-D^2)*q) := by
  let s := Real.sqrt (d^2+q)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : s^2 = d^2+q := Real.sq_sqrt (add_nonneg (sq_nonneg _) hq)
  have hu : d ≤ s := (sq_le_sq₀ hd hs).mp (by linarith only [ht,hq])
  have hv := pow_le_pow_left₀ (add_nonneg hD ha) hB 2
  have hh : (D*d+a*s)^2 ≤ D^2*d^2+(B^2-D^2)*s^2 := by
    linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg s),
      mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_nonneg hD ha) hs)]
  rw [ht] at hh
  exact Real.le_sqrt_of_sq_le (by change (D*d+a*s)^2 ≤ _; linarith only [hh])

end UniqueCFT.Rigidity.Velocity.Blend
end
