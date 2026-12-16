module

public import UniqueCFT.Entropy.Collar.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both wings are placed using one map. The height bound on the
thin wing retains the full factor h of its speed, while the large
wing is allowed to extend to arbitrarily distant points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Chart

open Entropy.Sweep Set

/-- Behind the second pole or to the left of the marked contact. -/
def rear (r b K : ℝ) := {z : ℂ | 0 < height r z ∧ height r z ≤ K*gap r z ∧
  2*(b*(2*r*z.re)) ≤ gap r z}

/-- Activity on the right, a positive fraction short of the second
pole. At h = 1 the last height bound is redundant. -/
def front (r b K h : ℝ) := {z : ℂ | 0 < height r z ∧ height r z ≤ K*gap r z ∧
  2*gap r z ≤ b*(2*r*z.re) ∧ height r z ≤ h*K*(b*(2*r*z.re))}

def span (b K : ℝ) := (4*K+1)*b

variable {r a b K h : ℝ} {z : ℂ}

theorem rear_window (r b K : ℝ) : rear r b K ⊆ window r b K := by
  rintro z ⟨_,hz,hs⟩
  refine ⟨hz,?_⟩
  have hx := neg_le_abs (axis r b z)
  unfold axis at hx ⊢
  linarith only [hs,hx]

theorem front_window (r b K h : ℝ) : front r b K h ⊆ window r b K := by
  rintro z ⟨_,hz,hs,_⟩
  refine ⟨hz,?_⟩
  have hx := le_abs_self (axis r b z)
  unfold axis at hx ⊢
  linarith only [hs,hx,gap_nonneg r z]

theorem front_of_height (hK : 0 ≤ K) (hz : 0 < height r z) (hu : height r z ≤ K*gap r z)
    (hs : 2*gap r z ≤ b*(2*r*z.re)) : z ∈ front r b K 1 := by
  refine ⟨hz,hu,hs,?_⟩
  rw [one_mul]
  exact hu.trans (mul_le_mul_of_nonneg_left (by linarith only [hs,gap_nonneg r z]) hK)

namespace Scale

variable (s : Scale r a b K)
include s

theorem span_pos : 0 < span b K :=
  mul_pos (by linarith only [s.curvature]) s.size

theorem image_rear : move r a b '' rear r b K ⊆ leftArm 1 (span b K) := by
  rintro _ ⟨z,hz,rfl⟩
  apply s.left hz.1 (rear_window _ _ _ hz) s.span_pos
  have hg := gap_pos hz.1
  have he : gap r z ≤ 2 * (-axis r b z) := by unfold axis; linarith only [hz.2.2]
  have ha : 0 < -axis r b z := by linarith only [he,hg]
  have hk := mul_le_mul_of_nonneg_left he s.curvature
  have ht := mul_le_mul_of_nonneg_left (hz.2.1.trans hk) s.size.le
  unfold span
  linarith only [ht,mul_pos s.size ha]

theorem image_front (hh : 0 < h) :
    move r a b '' front r b K h ⊆ rightArm 1 (h*span b K) := by
  rintro _ ⟨z,hz,rfl⟩
  apply s.right hz.1 (front_window _ _ _ _ hz) (mul_pos hh s.span_pos)
  have hg := gap_pos hz.1
  have he : b*(2*r*z.re) ≤ 2 * axis r b z := by unfold axis; linarith only [hz.2.2.1]
  have ha : 0 < axis r b z := by linarith only [he,hg,hz.2.2.1]
  have hk := mul_le_mul_of_nonneg_left he (mul_nonneg hh.le s.curvature)
  have ht := mul_le_mul_of_nonneg_left (hz.2.2.2.trans hk) s.size.le
  unfold span
  linarith only [ht,mul_pos hh (mul_pos s.size ha)]

end Scale
end UniqueCFT.Geometry.Collar.Chart
end
