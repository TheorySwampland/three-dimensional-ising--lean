module

public import UniqueCFT.Geometry.Roll.Forward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A straight motion of a disk with linearly decreasing radius.
The variables are absolute lengths in the lattice plane. The arc
parameter is measured from the positive imaginary axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real Metric

structure Run (R κ h : ℝ) : Prop where
  initial : 0 < R
  slope : κ ∈ Ioo 0 1
  duration : 0 ≤ h
  short : h ≤ R/2

def live (R κ s : ℝ) := R - κ*s

def swept (R κ t : ℝ) : Set ℂ :=
  {z | ∃ s ∈ Icc 0 t, dist z (s:ℂ) < live R κ s}

def wing (R κ t : ℝ) := swept R κ t \ ball 0 R

def sector (κ η : ℝ) := {θ : ℝ | θ ∈ Ioo 0 π ∧ κ+η < sin θ}

def mark (R κ s θ : ℝ) : ℂ := ⟨s+live R κ s*sin θ,live R κ s*cos θ⟩

def region (R κ h η : ℝ) :=
  (Function.uncurry (mark R κ)) '' (Ioo 0 h ×ˢ sector κ η)

variable {R κ s t h η θ : ℝ} {z : ℂ}

theorem initial_disk (ht : 0 ≤ t) : ball (0 : ℂ) R ⊆ swept R κ t :=
  fun _ hz => ⟨0,⟨le_rfl,ht⟩, by simpa only [live,mul_zero,sub_zero,Complex.ofReal_zero,mem_ball] using hz⟩

theorem current_disk (ht : 0 ≤ t) : ball (t:ℂ) (live R κ t) ⊆ swept R κ t :=
  fun _ hz => ⟨t,⟨ht,le_rfl⟩,hz⟩

theorem monotone (R κ : ℝ) : Monotone (swept R κ) :=
  fun _ _ he _ ⟨s,hs,hz⟩ => ⟨s,⟨hs.1,hs.2.trans he⟩,hz⟩

theorem swept_ball (hk : 0 ≤ κ) : swept R κ h ⊆ ball 0 (R+h) := by
  rintro z ⟨s,hs,hz⟩
  refine (dist_triangle z (s:ℂ) 0).trans_lt ?_
  rw [dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hs.1]
  rw [live] at hz
  linarith only [hz,hs.2,mul_nonneg hk hs.1]

theorem swept_open (R κ t : ℝ) : IsOpen (swept R κ t) := by
  rw [show swept R κ t = ⋃ s ∈ Icc 0 t, ball (s:ℂ) (live R κ s) by
    ext z; simp [swept]]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem live_shift (R κ s t : ℝ) : live R κ t = live R κ s + κ*(s-t) := by
  unfold live
  ring

theorem mark_sq (R κ s θ t : ℝ) :
    dist (mark R κ s θ) (t:ℂ)^2 =
      live R κ s^2 + 2*live R κ s*sin θ*(s-t) + (s-t)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [mark,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  linarith only [congrArg (fun x => live R κ s^2*x) (sin_sq_add_cos_sq θ)]

namespace Run

variable (g : Run R κ h)
include g

theorem radius_le (hs : s ∈ Icc 0 h) : live R κ s ≤ R :=
  sub_le_self _ (mul_nonneg g.slope.1.le hs.1)

theorem radius_lower (hs : s ∈ Icc 0 h) : R/2 ≤ live R κ s := by
  rw [live]
  linarith only [mul_le_of_le_one_left hs.1 g.slope.2.le,hs.2,g.short]

theorem pos (hs : s ∈ Icc 0 h) : 0 < live R κ s :=
  (half_pos g.initial).trans_le (g.radius_lower hs)

theorem mark_radius (hs : s ∈ Icc 0 h) (θ : ℝ) :
    dist (mark R κ s θ) (s:ℂ) = live R κ s := by
  rw [← sq_eq_sq₀ dist_nonneg (g.pos hs).le,mark_sq]
  simp

theorem slope_sq : κ^2 < 1 := by
  simpa only [one_pow] using (sq_lt_sq₀ g.slope.1.le zero_le_one).mpr g.slope.2

end Run
end UniqueCFT.Geometry.Roll.Linear
end
