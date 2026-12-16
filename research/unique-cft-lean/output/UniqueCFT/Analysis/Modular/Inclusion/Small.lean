module

public import UniqueCFT.Analysis.Modular.Inclusion.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The relative modular ratio on an interval

All normalization constants are fixed by the regular point πi on
the upper strip boundary. Dilation covariance here comes directly
from the two real boundary conditions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Borchers
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E} (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule)
    (hs : HalfSided M N)

theorem reference (v : E) : V hin (π * I) v = bottom M N (-Real.log 2) v := by
  have he := change_top 0
  rw [ofReal_zero, zero_add, Real.exp_zero, one_add_one_eq_two] at he
  rw [V, he, W_bottom]

include hin hs

theorem ratio_small {x : ℝ} (hp : 0 < x) (hu : x < 1) (v : E) :
    bottom M N (-Real.log (1-x)) (motion N (Real.log x) v) =
      motion N (Real.log x) (polar N (bottom M N (-Real.log 2) (polar N v))) := by
  have ht := Real.log_neg hp hu
  have he := ((V_family hin).half_sided N (lower_side hin hs) (upper_side hin hs)
    (Real.log x) ht.ne v).1
  rw [reference, V, change_lower ht, Real.exp_log hp, W_bottom] at he
  exact he

theorem ratio_large {x : ℝ} (hu : 1 < x) (v : E) :
    upper M N (-Real.log (x-1)) (motion N (Real.log x) v) =
      motion N (Real.log x) (polar N (bottom M N (-Real.log 2) (polar N v))) := by
  have ht := Real.log_pos hu
  have he := ((V_family hin).half_sided N (lower_side hin hs) (upper_side hin hs)
    (Real.log x) ht.ne' v).1
  rw [reference, V, change_right ht, Real.exp_log (zero_lt_one.trans hu), W_upper] at he
  exact he

theorem ratio_negative {x : ℝ} (hp : 0 < x) (v : E) :
    bottom M N (-Real.log (1+x)) (motion N (Real.log x) v) =
      motion N (Real.log x) (bottom M N (-Real.log 2) v) := by
  by_cases ht : Real.log x = 0
  · have he : x = 1 := by simpa [Real.exp_log hp] using congrArg Real.exp ht
    rw [he, Real.log_one, motion_zero, motion_zero, one_add_one_eq_two]
  have he := ((V_family hin).half_sided N (lower_side hin hs) (upper_side hin hs)
    (Real.log x) ht v).2
  rw [reference, V, change_top, Real.exp_log hp, W_bottom] at he
  exact he

end UniqueCFT.Modular.Inclusion
end
