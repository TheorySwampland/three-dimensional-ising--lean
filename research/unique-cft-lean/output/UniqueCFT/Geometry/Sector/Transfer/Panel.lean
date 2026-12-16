module

public import UniqueCFT.Geometry.Sector.Corners
public import UniqueCFT.Geometry.Sector.Transfer.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two equal-curvature disks with vertices on the same vertical
level. Flattening their two outer tails leaves a bounded tent.
The sign records on which side of the first disk we are working. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer

open Set Wedge

structure Panel where
  c : ℝ
  t : ℝ
  z : ℝ
  m : ℝ
  s : ℝ
  hc : 0 < c
  ht : 0 < t
  hm : 0 < m
  hs : s = 1 ∨ s = -1

namespace Panel
variable (p : Panel)

def u (y : ℝ) := p.s * (y-p.z)
def center := p.z + 2*p.s*p.m
def pivot := p.z + p.s*p.m
def Q := parabola p.t p.z p.c
def R := parabola p.t p.center p.c
def left (y : ℝ) := p.c + p.t * max 0 (p.u y)^2
def right (y : ℝ) := p.c + p.t * max 0 (2*p.m-p.u y)^2
def pair : Profile := p.Q ⊓ p.R
def half : Profile := p.left ⊓ p.R
def tent : Profile := p.left ⊓ p.right
def change (y : ℝ) := p.t * max 0 (min (p.u y) (p.m - p.u y))^2

theorem sq : p.s^2 = 1 := by rcases p.hs with h | h <;> rw [h] <;> norm_num

theorem Q_eq (y : ℝ) : p.Q y = p.c + p.t * p.u y ^ 2 := by
  rw [Q,parabola,u,mul_pow,p.sq,one_mul]

theorem R_eq (y : ℝ) : p.R y = p.c + p.t * (2*p.m-p.u y)^2 := by
  rw [R,parabola,show 2*p.m-p.u y = -p.s*(y-p.center) by
    rcases p.hs with h|h <;> rw [u,center,h] <;> ring,
    mul_pow,neg_sq,p.sq,one_mul]

theorem Q_le {y : ℝ} (h : p.u y ≤ p.m) : p.Q y ≤ p.R y := by
  rw [p.Q_eq,p.R_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_nonneg p.hm.le (sub_nonneg.mpr h)]) p.ht.le)

theorem R_le {y : ℝ} (h : p.m ≤ p.u y) : p.R y ≤ p.Q y := by
  rw [p.Q_eq,p.R_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_nonneg p.hm.le (sub_nonneg.mpr h)]) p.ht.le)

theorem left_le (y : ℝ) : p.left y ≤ p.Q y := by
  rw [left,p.Q_eq]
  rcases le_total (p.u y) 0 with h|h
  · rw [max_eq_left h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg p.ht.le (sq_nonneg _))
  · rw [max_eq_right h]

theorem right_le (y : ℝ) : p.right y ≤ p.R y := by
  rw [right,p.R_eq]
  rcases le_total (2*p.m-p.u y) 0 with h|h
  · rw [max_eq_left h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg p.ht.le (sq_nonneg _))
  · rw [max_eq_right h]

theorem tent_le_half : p.tent ≤ p.half := inf_le_inf le_rfl p.right_le
theorem half_le_pair : p.half ≤ p.pair := inf_le_inf p.left_le le_rfl
theorem tent_le_pair : p.tent ≤ p.pair := p.tent_le_half.trans p.half_le_pair
theorem pair_le_Q : p.pair ≤ p.Q := inf_le_left
theorem pair_le_R : p.pair ≤ p.R := inf_le_right
theorem change_nonneg (y : ℝ) : 0 ≤ p.change y := mul_nonneg p.ht.le (sq_nonneg _)

theorem tent_lower (y : ℝ) : p.c + p.change y ≤ p.tent y := by
  apply le_min
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_left ..)) _) p.ht.le)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
        ((min_le_right ..).trans (by linarith only [p.hm]))) _) p.ht.le)

theorem tent_upper (y : ℝ) : p.tent y ≤ p.c + p.t * p.m^2 := by
  rcases le_total (p.u y) p.m with h|h
  · exact (min_le_left _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_left ..) (max_le p.hm.le h) _) p.ht.le))
  · exact (min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_left ..) (max_le p.hm.le (by linarith only [h])) _) p.ht.le))

theorem change_left {y : ℝ} (h : p.u y ≤ 0) : p.change y = 0 := by
  rw [change,max_eq_left ((min_le_left ..).trans h),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

theorem change_right {y : ℝ} (h : p.m ≤ p.u y) : p.change y = 0 := by
  rw [change,max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr h)),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

theorem half_eq {y : ℝ} (h : 0 ≤ p.u y) : p.half y = p.pair y := by
  simp only [half,pair,Pi.inf_apply,left,max_eq_right h,p.Q_eq]

theorem tent_eq {y : ℝ} (h : p.u y ≤ 2*p.m) : p.tent y = p.half y := by
  simp only [tent,half,Pi.inf_apply,right,max_eq_right (sub_nonneg.mpr h),p.R_eq]

theorem tent_eq_Q {y : ℝ} (h₁ : 0 ≤ p.u y) (h₂ : p.u y ≤ p.m) : p.tent y = p.Q y := by
  rw [p.tent_eq (by linarith only [p.hm,h₂]),p.half_eq h₁,pair,Pi.inf_apply,
    min_eq_left (p.Q_le h₂)]

theorem cont_Q : Continuous p.Q := by unfold Q parabola; fun_prop
theorem cont_R : Continuous p.R := by unfold R parabola; fun_prop
theorem cont_left : Continuous p.left := by unfold left u; fun_prop
theorem cont_right : Continuous p.right := by unfold right u; fun_prop
theorem cont_pair : Continuous p.pair := p.cont_Q.min p.cont_R
theorem cont_half : Continuous p.half := p.cont_left.min p.cont_R
theorem cont_tent : Continuous p.tent := p.cont_left.min p.cont_right
theorem cont_change : Continuous p.change := by unfold change u; fun_prop

end Panel
end UniqueCFT.Geometry.Sector.Transfer
end
