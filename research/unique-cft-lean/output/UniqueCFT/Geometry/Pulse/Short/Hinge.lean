module

public import UniqueCFT.Geometry.Pulse.Tilt
public import UniqueCFT.Geometry.Pulse.Slice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A spacelike graph with one boosted half

The upper half of the original plane stays fixed. The lower half
is tilted, with the null ridge as the common edge.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set
open scoped NNReal

variable {r : ℝ}

def speed (r : ℝ) : ℝ := (1-r^2)/(1+r^2)

theorem speed_nonneg (hr : 0 < r) (hr' : r ≤ 1) : 0 ≤ speed r :=
  div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr.le hr')) (by positivity)

theorem speed_lt (hr : 0 < r) : speed r < 1 := by
  rw [speed, div_lt_one (by positivity : 0 < 1+r^2)]
  linarith only [sq_pos_of_pos hr]

def hinge (hr : 0 < r) (hr' : r ≤ 1) : Slice where
  height z := min (speed r * z.im) 0
  speed := ⟨_,speed_nonneg hr hr'⟩
  strict := speed_lt hr
  lip := by
    apply LipschitzWith.min_const
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul,abs_of_nonneg (speed_nonneg hr hr'), dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (x-y)) (speed_nonneg hr hr')

theorem hinge_cases {hr : 0 < r} {hr' : r ≤ 1} {q : Point}
    (hq : q ∈ (hinge hr hr').graph) :
    (∃ z : ℂ, 0 < z.im ∧ q = plane z) ∨
    (∃ z : ℂ, z.im ≤ 0 ∧ q = tilt hr 0 (plane z)) := by
  change min (speed r * (position q).im) 0 = time q at hq
  rcases lt_or_ge 0 (position q).im with h | h
  · rw [min_eq_right (mul_nonneg (speed_nonneg hr hr') h.le)] at hq
    refine Or.inl ⟨position q,h,?_⟩
    simp only [position,plane]
    unfold time at hq
    exact Prod.ext (by linarith only [hq]) (Prod.ext rfl (by linarith only [hq]))
  rw [min_eq_left (mul_nonpos_of_nonneg_of_nonpos (speed_nonneg hr hr') h)] at hq
  have ht := mul_nonpos_of_nonneg_of_nonpos (speed_nonneg hr hr') h
  rw [hq] at ht
  have hv : q.2.2 ≤ 0 := by
    simp only [position,time] at h ht
    linarith only [h,ht]
  refine Or.inr ⟨⟨q.2.1,r*q.2.2⟩,mul_nonpos_of_nonneg_of_nonpos hr.le hv,?_⟩
  have hu : q.1 = r*(r*q.2.2) := by
    simp only [speed,position,time] at hq
    field_simp at hq
    linarith only [hq]
  exact Prod.ext hu (Prod.ext rfl (by simp [tilt_apply,plane,hr.ne']))

end UniqueCFT.Geometry.Pulse.Short
end
