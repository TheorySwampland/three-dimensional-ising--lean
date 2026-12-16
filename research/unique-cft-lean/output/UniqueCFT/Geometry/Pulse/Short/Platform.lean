module

public import UniqueCFT.Geometry.Pulse.Short.Room
public import UniqueCFT.Geometry.Wedge.Boost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flattening one rail in a physical Poincaré frame

The transverse coordinate retains its physical unit. The boost converts a vertical
displacement of size s to one of size ρ. In particular no dilation covariance is
needed to compare the two profiles.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {a L C ρ s x : ℝ} {i : Rails a L}

def width (C : ℝ) := 1 / (64 * C^2)

def platformDepth (C : ℝ) := (width C)^2 / (32 * C)

theorem width_pos (hc : 1 ≤ C) : 0 < width C := by
  have : 0 < C := zero_lt_one.trans_le hc
  unfold width
  positivity

theorem depth_pos (hc : 1 ≤ C) : 0 < platformDepth C :=
  div_pos (pow_pos (width_pos hc) _) (mul_pos (by norm_num) (zero_lt_one.trans_le hc))

/-- The promise of clearance is in the original coordinates, where the
background remains bounded, even if the shear is arbitrarily large. -/
structure Platform (i : Rails a L) (C ρ s x : ℝ) where
  room : Room i C ρ s x
  B : ℝ
  frame : FrameBound i C ρ s x B
  roof : Profile
  continuous : Continuous roof
  bounded : ∃ M : ℝ, ∀ y, |roof y| ≤ M
  above : i.g ≤ roof
  rise : ∀ y, roof y - i.g y ≤ s / (2*C)
  supported : ∀ y, roof y ≠ i.g y → |y-x| ≤ ρ/C
  flat : ∀ y, |y| ≤ width C * ρ → roof (y+x) = i.g x + 2*B*y + s/(4*C)

namespace Platform

variable (p : Platform i C ρ s x)

def offset := 2*p.B*x - i.g x - s/(4*C)

def F : Point ≃ₜ Point where
  toFun := boost (ρ/s) ∘ nullMove (-x) (-p.B) p.offset
  invFun := nullMove x p.B (2*p.B*x-p.offset) ∘ boost (ρ/s)⁻¹
  left_inv q := by
    simp only [Function.comp_apply, boost_inv (div_pos p.room.width p.room.height),
      nullMove_comp, add_neg_cancel]
    rw [show 2*p.B*x-p.offset+p.offset+2*p.B*(-x) = 0 by ring]
    simp [nullMove]
  right_inv q := by
    simp only [Function.comp_apply, nullMove_comp, neg_add_cancel]
    rw [show p.offset + (2*p.B*x-p.offset) + 2*(-p.B)*x = 0 by ring]
    have h : 0 < ρ/s := div_pos p.room.width p.room.height
    simp only [nullMove,mul_zero,zero_mul,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    simpa only [inv_inv] using boost_inv (inv_pos.mpr h) q
  continuous_toFun := by
    unfold boost nullMove
    fun_prop
  continuous_invFun := by
    unfold boost nullMove
    fun_prop

theorem F_apply (q : Point) :
    p.F q = boost (ρ/s) (nullMove (-x) (-p.B) p.offset q) := rfl

def h : Profile := fun y => (ρ/s) * (p.roof (y+x) - i.g x - 2*p.B*y - s/(4*C))

def move (_p : Platform i C ρ s x) (f : Profile) : Profile := fun y => (ρ/s) * f (y+x)

theorem h_zero {y : ℝ} (hy : |y| ≤ width C * ρ) : p.h y = 0 := by
  rw [h,p.flat y hy]
  ring

theorem h_continuous : Continuous p.h := by
  exact continuous_const.mul ((((p.continuous.comp (continuous_id.add continuous_const)).sub
    continuous_const).sub (continuous_const.mul continuous_id)).sub continuous_const)

end Platform
end UniqueCFT.Geometry.Pulse.Short
end
