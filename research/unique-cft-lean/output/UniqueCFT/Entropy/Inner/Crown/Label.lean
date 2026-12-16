module

public import UniqueCFT.Geometry.Crown.SweepScale
public import UniqueCFT.Entropy.Inner.Polygon.Label
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing the inradius label to the separation of the tangency
points. The entire label interval fits into a common strip of X
values for which both endpoint disks are available at every radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown

open Real Set Polygon
open Entropy.Sweep.Inner.Polygon

def abscissa (n : ℕ) (v r x : ℝ) :=
  side n (radius n v x r) r / 2 + r*sin (angle n)

def extent (n : ℕ) (r X : ℝ) := 2*(X-r*sin (angle n))

def crossSection (n : ℕ) (N : ℝ) : Set ℝ := Icc (2*N*sin (angle n)) (2*N)

variable {n : ℕ} {v r x y N X : ℝ}

theorem extent_abscissa (n : ℕ) (v r x : ℝ) :
    extent n r (abscissa n v r x) = side n (radius n v x r) r := by
  unfold extent abscissa
  ring

theorem abscissa_eq (n : ℕ) (v r x : ℝ) :
    abscissa n v r x = abscissa n v r 0 + (sideSpeed n v r/2)*x := by
  unfold abscissa
  linarith only [side_affine n v r 0 x]

theorem abscissa_mono (hn : 256 ≤ n) (hv : 0 < v) (hr : 0 < r) (hx : x ≤ y) :
    abscissa n v r x ≤ abscissa n v r y := by
  rw [abscissa_eq n v r x,abscissa_eq n v r y]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
    (half_pos (sideSpeed_pos (by omega) hv hr)).le)

theorem label_mass (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hr : 0 < r) : r ≤ (n:ℝ) * (sideSpeed n v r/2 * (1/48)) := by
  have h₁ := mul_le_mul_of_nonneg_right (scale_large hn hv hl) hr.le
  have h₂ := mul_le_mul_of_nonneg_right (sideFactor_bounds (by omega : 2 ≤ n)).1
    (show 0 ≤ (n:ℝ)*v*r by positivity)
  unfold sideSpeed
  linarith only [h₁,h₂,hr]

theorem sine_bounds (hn : 256 ≤ n) : 0 ≤ sin (angle n) ∧ sin (angle n) ≤ 2/(n:ℝ) := by
  refine ⟨(div_nonneg zero_le_one (Nat.cast_nonneg _)).trans (sine_lower hn),
    (sin_le (angle_bounds hn).1.le).trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith only [pi_lt_four]) (Nat.cast_nonneg _)

theorem abscissa_mem (hn : 256 ≤ n) (hv : v ∈ Ioc (0:ℝ) 1)
    (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hN : 0 < N) (hr : r ∈ Icc N (2*N))
    (hx : x ∈ Icc (1/16:ℝ) (1/12)) :
    abscissa n v r x ∈ crossSection n N := by
  have hp := hN.trans_le hr.1
  have hs := sine_bounds hn
  have hh := side_bounds hn hv.1 hl hx hp
  have he : sin (angle n) ≤ v/32 := hs.2.trans (by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    linarith only [scale_large hn hv.1 hl])
  have ht := mul_le_mul_of_nonneg_left he hp.le
  unfold abscissa
  refine ⟨?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hr.1 hs.1,hh.1,ht]
  · linarith only [hh.2,ht,mul_le_mul_of_nonneg_right hv.2 hp.le,hp,hr.2]

theorem extent_nonneg (hn : 256 ≤ n) (hr : r ∈ Icc N (2*N)) (hx : X ∈ crossSection n N) :
    0 ≤ extent n r X :=
  mul_nonneg zero_le_two (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hr.2 (sine_bounds hn).1).trans hx.1))

end UniqueCFT.Geometry.Crown
end
