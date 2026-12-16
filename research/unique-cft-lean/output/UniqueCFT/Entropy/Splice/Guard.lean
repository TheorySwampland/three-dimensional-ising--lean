module

public import UniqueCFT.Entropy.Splice.Wing
public import UniqueCFT.Entropy.Loop.Splice.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A guard at a fixed physical radius. The active set and its
positive-side plate outside this disk fit the same short front.
The rest of the plate lies behind the marked point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart

structure Guard (g : Bend) (r b : ℝ) : Prop where
  reserve : g.Reserve r
  size : 0 < b
  small : b ≤ 1/16
  aperture : 8*g.X ≤ b*r
  wide : g.X ≤ 1024*g.d
  deep : 64*g.X^2 ≤ r*g.d

def stream (r b : ℝ) := {z : ℂ | z - pole r ∈ forward r b}

def wake (r b : ℝ) := {z : ℂ | 0 < height r (z-pole r) ∧
  height r (z-pole r) < curvature*gap r (z-pole r) ∧
  2*(b*(2*r*z.re)) < gap r (z-pole r)}

variable {g : Bend} {r b : ℝ} {z : ℂ}

theorem wake_open (r b : ℝ) : IsOpen (wake r b) := by
  have hh : Continuous (fun z : ℂ => height r (z-pole r)) := by
    simp only [height_norm]
    fun_prop
  have hg : Continuous (fun z : ℂ => gap r (z-pole r)) := by unfold gap; fun_prop
  exact (isOpen_lt continuous_const hh).inter ((isOpen_lt hh (continuous_const.mul hg)).inter
    (isOpen_lt (continuous_const.mul
      (continuous_const.mul (continuous_const.mul Complex.continuous_re))) hg))

theorem shifted_gap (r : ℝ) (z : ℂ) : gap r (z-pole r) = z.re^2 + z.im^2 := by
  simp only [gap,Complex.sub_re,Complex.sub_im,pole]
  ring

theorem shifted_height (r : ℝ) (z : ℂ) :
    height r (z-pole r) = z.re^2 + z.im^2 + 2*r*z.im := by
  rw [height_norm,← dist_eq_norm,pole_dist]

theorem above (hr : 0 < r) (hz : r < dist z (pole r)) :
    0 < height r (z-pole r) := by
  rw [height_norm,← dist_eq_norm,sub_pos]
  exact (sq_lt_sq₀ hr.le dist_nonneg).mpr hz

namespace Guard

variable (h : Guard g r b)
include h

theorem width : 128*g.X ≤ r := by
  linarith only [h.aperture,mul_le_mul_of_nonneg_right h.small h.reserve.pos.le]

theorem thickness : 2*g.d ≤ r := by
  linarith only [h.width,g.narrow,g.radius]

theorem capacity (hz : 0 < height r (z-pole r)) (hy : z.im < 0) :
    height r (z-pole r) < curvature*gap r (z-pole r) := by
  have hg := gap_pos hz
  rw [shifted_gap] at hg
  rw [curvature,shifted_height,shifted_gap]
  linarith only [hg,mul_neg_of_pos_of_neg h.reserve.pos hy]

theorem front_box (hz : z ∈ g.box) (hx : 0 < z.re) (hh : r < dist z (pole r)) :
    z ∈ stream r b := by
  have hh' := above h.reserve.pos hh
  refine ⟨hh',h.capacity hh' hz.2.2.2,?_⟩
  rw [shifted_gap,Complex.sub_re,pole]
  dsimp only
  have hv : -2*z.im ≤ r := by
    linarith only [hz.2.2.1,h.width,g.narrow,g.radius]
  have hy := mul_le_mul_of_nonneg_right hv (neg_nonneg.mpr hz.2.2.2.le)
  rw [shifted_height] at hh'
  have h₁ : 2*z.re ≤ b*r := by linarith only [hz.2.1,g.narrow,g.radius,h.aperture]
  linarith only [hy,hh',mul_le_mul_of_nonneg_right h₁ hx.le,sq_nonneg z.im]

theorem back_box (hz : z ∈ g.box) (hx : z.re ≤ 0) (hh : r < dist z (pole r)) :
    z ∈ wake r b := by
  have hh' := above h.reserve.pos hh
  refine ⟨hh',h.capacity hh' hz.2.2.2,lt_of_le_of_lt ?_ (gap_pos hh')⟩
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonneg_of_nonpos h.size.le
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos h.reserve.pos).le hx))

theorem active : g.active ⊆ stream r b ∪ sphere (pole r) r := by
  intro z hz
  have he : r ≤ dist z (pole r) :=
    le_of_not_gt fun ht => disjoint_left.mp h.reserve.near hz (Or.inr ht)
  exact he.eq_or_lt.elim (fun ht => Or.inr ht.symm)
    (fun ht => Or.inl (h.front_box (g.active_box hz) hz.1.1.1 ht))

theorem plate : g.filled r ⊆ stream r b ∪ wake r b ∪ ball (pole r) r ∪ sphere (pole r) r := by
  rintro z (hz|hz)
  · rcases lt_trichotomy (dist z (pole r)) r with ht|ht|ht
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
    exact Or.inl (Or.inl ((lt_or_ge 0 z.re).imp
      (fun hx => h.front_box hz.1 hx ht) (fun hx => h.back_box hz.1 hx ht)))
  exact Or.inl (Or.inr hz)

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
