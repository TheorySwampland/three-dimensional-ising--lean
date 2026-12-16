module

public import UniqueCFT.Geometry.Collar.Window
public import UniqueCFT.Entropy.Contact.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The image fits the actual straight tube, including its rounded
end. The short side is estimated using its height alone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Chart

open Entropy.Sweep Complex Metric Set

variable {z : ℂ} {v r a b K : ℝ}

/-- A linear bound on radial excess suffices even outside the
rectangular part of the tube. -/
theorem mem_right (hv : 0 < v) (hz : 0 < height 1 z) (hy : |z.im| < 1)
    (hx : height 1 z < v*z.re) : z ∈ rightArm 1 v := by
  have hp : 0 < z.re := pos_of_mul_pos_right (hz.trans hx) hv.le
  refine ⟨?_,fun h => hz.not_ge ((mem_closed_iff one_pos).mp h)⟩
  apply (mem_tube_iff_exists hv.le).mpr
  rcases le_total z.re v with h | h
  · refine ⟨z.re,⟨hp.le,h⟩,?_⟩
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq]
    have he := (sq_lt_sq₀ (abs_nonneg z.im) zero_le_one).mpr hy
    rw [sq_abs] at he
    simpa [normSq_apply,pow_two] using he
  refine ⟨v,⟨hv.le,le_rfl⟩,?_⟩
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq,normSq_apply]
  simp only [height,normSq_apply,sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at hx ⊢
  nlinarith only [hx,mul_le_mul_of_nonneg_left h hv.le]

theorem mem_left (hv : 0 < v) (hz : 0 < height 1 z) (hy : |z.im| < 1)
    (hx : height 1 z < v*(-z.re)) : z ∈ leftArm 1 v := by
  have ht := mem_right (z := -z) hv (by simpa [height] using hz)
    (by simpa using hy) (by simpa [height] using hx)
  obtain ⟨h₁,h₂,h₃⟩ := mem_tube.mp ht.1
  simp only [neg_re,neg_im,chord,neg_sq,abs_neg] at h₁ h₂ h₃
  refine ⟨mem_tube.mpr ⟨hy,?_,?_⟩,fun h => hz.not_ge ((mem_closed_iff one_pos).mp h)⟩
  all_goals unfold chord; linarith only [h₂,h₃]

theorem Scale.right (h : Scale r a b K) (hz : 0 < height r z) (hw : z ∈ window r b K)
    (hv : 0 < v) (he : 2*b*height r z < v*axis r b z) :
    move r a b z ∈ rightArm 1 v := by
  apply mem_right hv (h.exterior hz hw) (h.strip hz hw)
  have hd := h.regular hw
  rw [move_height hd,move_re,← mul_div_assoc,div_lt_div_iff_of_pos_right (normSq_pos.mpr hd)]
  linarith only [mul_lt_mul_of_pos_left he h.pos]

theorem Scale.left (h : Scale r a b K) (hz : 0 < height r z) (hw : z ∈ window r b K)
    (hv : 0 < v) (he : 2*b*height r z < v*(-axis r b z)) :
    move r a b z ∈ leftArm 1 v := by
  apply mem_left hv (h.exterior hz hw) (h.strip hz hw)
  have hd := h.regular hw
  rw [move_height hd,move_re,← neg_div,← mul_div_assoc,div_lt_div_iff_of_pos_right (normSq_pos.mpr hd)]
  linarith only [mul_lt_mul_of_pos_left he h.pos]

end UniqueCFT.Geometry.Collar.Chart
end
