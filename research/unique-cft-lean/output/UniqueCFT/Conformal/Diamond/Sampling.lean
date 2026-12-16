module

public import UniqueCFT.Conformal.Diamond.Reading
import Mathlib.Tactic.Module

/-! Nine vertical diamonds of one radius control the graph norms of
every ordinary generator on the common domain. Odd differences give
the dilation and boosts, even and mixed differences give translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Reading

open QFTInfra.Foundation

/-- Translation samples, independent of radius or domain. -/
def sample : Fin 9 → Point 2 :=
  ![0, time, -time, space 0, -space 0, space 1, -space 1, time + space 0, time + space 1]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r : Reading E} {L R : ℝ}

/-- The radius-weighted difference of two centered modular generators. -/
def difference (r : Reading E) (R : ℝ) (x : Point 2) : E :=
  R • (centered r.K R 0 - centered r.K R (-x))

namespace Pullback

variable (g : r.Pullback L) (hr : 0 < R) (hR : L < 2*R)
include g hr hR

theorem difference_eq (x : Point 2) :
    r.difference R x = x 0 • r.D + r.P (realTimeVector x) + x 1 • r.B 0 + x 2 • r.B 1 := by
  have h := g x R R hr hR hr hR
  rw [origin, generator, generator] at h
  rw [difference]
  have he := congrArg (fun a => a - ((R^2/2) • r.P time - R • Diamond.centered r.K R 0)) h
  linear_combination (norm := module) he

theorem dilation :
    r.D = (1/2 : ℝ) • (r.difference R time - r.difference R (-time)) := by
  have hv : realTimeVector (-time) = realTimeVector time := by
    simp [realTimeVector, minkowski, time]
  rw [g.difference_eq hr hR, g.difference_eq hr hR, hv]
  simp only [Pi.neg_apply, time_zero, neg_smul, show time 1 = 0 by rfl, show time 2 = 0 by rfl]
  module

theorem energy :
    r.P time = r.difference R time + r.difference R (-time) := by
  have hv : realTimeVector (-time) = realTimeVector time := by
    simp [realTimeVector, minkowski, time]
  have he : realTimeVector time = (1/2 : ℝ) • time := by
    rw [realTimeVector, time_zero, minkowski_time, time_zero]
    module
  rw [g.difference_eq hr hR, g.difference_eq hr hR, hv, he, map_smul]
  simp only [Pi.neg_apply, neg_smul]
  module

theorem lorentz (j : Fin 2) :
    r.B j = (1/2 : ℝ) • (r.difference R (space j) - r.difference R (-space j)) := by
  have hv : realTimeVector (-space j) = realTimeVector (space j) := by
    simp [realTimeVector, minkowski]
  rw [g.difference_eq hr hR, g.difference_eq hr hR, hv]
  fin_cases j <;> norm_num [space, Pi.single_apply] <;> module

theorem spatial (j : Fin 2) :
    r.P (space j) = r.difference R (time + space j) - r.difference R time -
      r.difference R (space j) := by
  have he : realTimeVector (time + space j) =
      realTimeVector time + realTimeVector (space j) + space j := by
    have hz : minkowski (time + space j) (time + space j) = 0 := by
      fin_cases j <;> norm_num [minkowski, time, space, Pi.single_apply]
    simp only [realTimeVector, Pi.add_apply, time_zero, space_zero, hz,
      minkowski_time, minkowski_space]
    module
  rw [g.difference_eq hr hR, g.difference_eq hr hR, g.difference_eq hr hR, he]
  simp only [map_add, Pi.add_apply]
  module

end Pullback

end UniqueCFT.Diamond.Reading
end
