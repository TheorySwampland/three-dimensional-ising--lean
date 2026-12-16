module

public import UniqueCFT.Lattice.Loop.ContactSmoothFlex
public import UniqueCFT.Lattice.Loop.ContactSmoothInset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Increasing the auxiliary radius while magnifying the old windows
by a smaller relative amount moves both the closed disks and the
closed core into the new open collar. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Tight

variable {m L ρ u v k x y : ℝ} {o b : Bool} {z : ℂ}

def factor (ρ u : ℝ) := (4*ρ+u)⁻¹

def move (m L ρ : ℝ) (o : Bool) (k : ℝ) (z : ℂ) :=
  k • (z-middle m L ρ o)+middle m L ρ o

theorem move_eq (m L ρ : ℝ) (o : Bool) (k : ℝ) (z : ℂ) :
    move m L ρ o k z = k • z-(k-1) • middle m L ρ o := by
  rw [move,smul_sub,sub_smul,one_smul,sub_sub_eq_add_sub,sub_add_eq_add_sub]

theorem move_side (m L ρ : ℝ) (o : Bool) (k : ℝ) (z : ℂ) :
    side m (move m L ρ o k z) = k*side m z := by rw [move_eq,side_move]

structure Grow (ρ u v k : ℝ) : Prop where
  positive : 0 < ρ
  expands : 1 < k
  value : k*(4*ρ+u) = 4*ρ+v

namespace Grow
variable (g : Grow ρ u v k)

theorem ratio (hρ : 0 < ρ) (hu : 0 < u) (hv : u < v) :
    Grow ρ u v (factor ρ u/factor ρ v) := by
  have h₁ : 0 < 4*ρ+u := by positivity
  have h₂ : 0 < 4*ρ+v := h₁.trans (add_lt_add_right hv _)
  refine ⟨hρ,?_,?_⟩
  · rw [factor,factor,one_lt_div (inv_pos.mpr h₂),inv_lt_inv₀ h₂ h₁]
    exact add_lt_add_right hv _
  rw [factor,factor,div_inv_eq_mul]
  field_simp

include g

theorem pos : 0 < k := zero_lt_one.trans g.expands

theorem radius_lt : k*u < v := by
  linarith only [g.value,mul_lt_mul_of_pos_right g.expands g.positive]

theorem width_lt : k*(2*ρ+u) < 2*ρ+v := by
  linarith only [g.value,mul_lt_mul_of_pos_right g.expands g.positive]

theorem depth_lt (x : ℝ) : k*(ρ+depth u x) < ρ+depth v (k*x) := by
  rw [depth,depth,abs_mul,abs_of_pos g.pos]
  have h := mul_lt_mul_of_pos_right g.expands g.positive
  rcases le_total 0 ((|x|-2*u)/4) with he|he
  · rw [max_eq_right he]
    linarith only [g.value,h,le_max_right (0:ℝ) ((k*|x|-2*v)/4)]
  rw [max_eq_left he,add_zero]
  linarith only [g.value,h,le_max_left (0:ℝ) ((k*|x|-2*v)/4)]

theorem core_inside (hz : z ∈ closure (core m L ρ u o)) :
    move m L ρ o k z ∈ core m L ρ v o := by
  obtain ⟨hx,hy⟩ := core_close hz
  rw [core,mem_ofPred_eq,move_eq,side_move,offset_move,abs_mul,abs_mul,abs_of_pos g.pos]
  exact ⟨(mul_le_mul_of_nonneg_left hx g.pos.le).trans_lt g.width_lt,
    (mul_le_mul_of_nonneg_left hy g.pos.le).trans_lt (g.depth_lt _)⟩

theorem shift_disk (hu : 0 < u) (h : x^2+y^2 ≤ u^2) :
    (k*x)^2+(k*y+3*ρ*(k-1))^2 < v^2 := by
  have hh : y ≤ u := by
    apply (le_abs_self _).trans
    rw [← sq_le_sq₀ (abs_nonneg _) hu.le,sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  let d := 3*ρ*(k-1)
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) g.positive) (sub_pos.mpr g.expands)
  have he : k*u+d < v := by
    unfold d
    linarith only [g.value,mul_lt_mul_of_pos_right g.expands g.positive]
  refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ he
    (add_pos (mul_pos g.pos hu) hd).le (by decide : 2 ≠ 0))
  change (k*x)^2+(k*y+d)^2 ≤ (k*u+d)^2
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg k),
    mul_le_mul_of_nonneg_left hh (mul_pos g.pos hd).le]

theorem disk_inside (hu : 0 < u) (hz : z ∈ closure (base m L ρ u o b)) :
    move m L ρ o k z ∈ base m L ρ v o b := by
  have hv := (mul_pos g.pos hu).trans g.radius_lt
  rw [mem_base,← sq_lt_sq₀ (norm_nonneg _) hv.le,frame_sq,move_eq,side_move,high_move]
  rw [show k*high m L ρ o b z-(k-1)*(radius L ρ b+ρ)-(radius L ρ b-v) =
    k*(high m L ρ o b z-(radius L ρ b-u))+3*ρ*(k-1) by linarith only [g.value]]
  exact g.shift_disk hu (base_close hz)

theorem joint_inside (hu : 0 < u) (hz : z ∈ closure (joint m L ρ u o)) :
    move m L ρ o k z ∈ joint m L ρ v o := by
  rw [joint,closure_union] at hz
  exact hz.imp (g.disk_inside hu) (g.disk_inside hu)

theorem room_inside (hu : 0 < u) (hz : z ∈ closure (room m L ρ u o)) :
    move m L ρ o k z ∈ room m L ρ v o := by
  rw [room,closure_union] at hz
  exact hz.imp g.core_inside (g.joint_inside hu)

end Grow
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
