module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A fractional linear change of frame for a tangent disk of radius
r. Homogeneous coordinates avoid an auxiliary pole at the opposite
point of the disk. The zero of the new horizontal coordinate separates
the two wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Chart

open Complex Metric Set

def A (a b : ℝ) : ℂ := ⟨a+b,-1⟩
def B (r a b : ℝ) : ℂ := ⟨-r,r*(b-a)⟩
def C (a b : ℝ) : ℂ := ⟨-1,a-b⟩
def D (r a b : ℝ) : ℂ := ⟨r*(a+b),r⟩

def num (r a b : ℝ) (z : ℂ) := A a b*z + B r a b
def den (r a b : ℝ) (z : ℂ) := C a b*z + D r a b
def move (r a b : ℝ) (z : ℂ) := num r a b z / den r a b z

/-- Squared distance to the marked pole at the top of the disk. -/
def gap (r : ℝ) (z : ℂ) := z.re ^ 2 + (z.im-r)^2

def height (r : ℝ) (z : ℂ) := normSq z - r^2
def axis (r b : ℝ) (z : ℂ) := b * (2*r*z.re) - gap r z
def weight (r b : ℝ) (z : ℂ) :=
  b^2 * (z.re^2 + (z.im+r)^2) - 2*b*(2*r*z.re) + gap r z

theorem determinant (r a b : ℝ) :
    A a b * D r a b - B r a b * C a b = ↑(4*r*a*b) := by
  apply Complex.ext <;> simp [A,B,C,D] <;> ring

theorem weight_identity (r b : ℝ) (z : ℂ) :
    gap r z * weight r b z = axis r b z ^ 2 + (b * height r z)^2 := by
  simp only [weight, axis, gap, height, normSq_apply]
  ring

theorem den_identity (r a b : ℝ) (z : ℂ) :
    normSq (den r a b z) = weight r b z + a^2*gap r z - 2*a*b*height r z := by
  simp [den,C,D,weight,gap,height,normSq_apply]
  ring

theorem radial (r a b : ℝ) (z : ℂ) :
    normSq (num r a b z) - normSq (den r a b z) = 4*a*b*height r z := by
  simp [num,den,A,B,C,D,height,normSq_apply]
  ring

theorem radial_inverse (r a b : ℝ) (w : ℂ) :
    normSq (D r a b*w-B r a b) - r^2*normSq (A a b-C a b*w) =
      4*a*b*r^2*(normSq w - 1) := by
  simp [A,B,C,D,normSq_apply]
  ring

theorem move_re (r a b : ℝ) (z : ℂ) :
    (move r a b z).re = 2*a*axis r b z / normSq (den r a b z) := by
  rw [move,div_re,← add_div]
  congr 1
  simp [num,den,A,B,C,D,axis,gap]
  ring

theorem move_im (r a b : ℝ) (z : ℂ) :
    (move r a b z).im = (weight r b z - a^2 * gap r z) / normSq (den r a b z) := by
  rw [move,div_im,← sub_div]
  congr 1
  simp [num,den,A,B,C,D,weight,gap]
  ring

theorem height_norm (r : ℝ) (z : ℂ) : height r z = ‖z‖^2 - r^2 := by
  rw [height, ← normSq_eq_norm_sq]

theorem gap_dist (r : ℝ) (z : ℂ) : gap r z = dist z (⟨0,r⟩ : ℂ)^2 := by
  rw [dist_eq_norm, ← normSq_eq_norm_sq]
  simp [gap,normSq_apply,pow_two]

theorem gap_nonneg (r : ℝ) (z : ℂ) : 0 ≤ gap r z := by
  rw [gap_dist]
  exact sq_nonneg _

variable {r a b : ℝ} {z : ℂ}

theorem gap_pos (h : 0 < height r z) : 0 < gap r z := by
  by_contra! hn
  have he := le_antisymm hn (gap_nonneg _ _)
  rw [gap_dist, sq_eq_zero_iff, dist_eq_zero] at he
  rw [he] at h
  simp [height,normSq_apply,pow_two] at h

theorem determinant_ne (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    A a b * D r a b - B r a b * C a b ≠ 0 := by
  rw [determinant]
  exact ofReal_ne_zero.mpr (by positivity)

end UniqueCFT.Geometry.Collar.Chart
end
