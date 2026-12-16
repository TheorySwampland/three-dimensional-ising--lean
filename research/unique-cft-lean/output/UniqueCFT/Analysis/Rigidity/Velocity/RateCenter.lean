module

public import UniqueCFT.Analysis.Rigidity.Velocity.RateRay
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Moving the center of a radial field changes its prediction at a
third point by at most the error on the base chord plus the diameter
times the logarithmic modulus. This bound does not use the maximum
speed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

variable {u : ℝ → ℝ} {C L R : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z v w : E}

theorem ray_at_radius (h : Blend u C L) (hL : 0 ≤ L) (hx : ‖x‖ ≤ R) :
    ‖ray u x - u (Real.log R) • x‖ ≤ L*(R - ‖x‖) := by
  rw [ray,← sub_smul,norm_smul,Real.norm_eq_abs]
  exact h.log_drop hL (norm_nonneg _) hx

omit [InnerProductSpace ℝ E] in
private theorem diameter_le (x y : E) :
    2 * max ‖x‖ (max ‖y‖ ‖x+y‖) ≤ ‖x‖+‖y‖+‖x+y‖ := by
  rw [two_mul]
  have h₁ := norm_sub_le (x+y) y
  have h₂ := norm_sub_le (x+y) x
  rw [add_sub_cancel_right] at h₁
  rw [add_sub_cancel_left] at h₂
  rcases max_choice ‖x‖ (max ‖y‖ ‖x+y‖) with he|he
  · rw [he]
    linarith only [h₁]
  rw [he]
  rcases max_choice ‖y‖ ‖x+y‖ with h'|h'
  · rw [h']
    linarith only [h₂]
  rw [h']
  linarith only [norm_add_le x y]

theorem ray_defect (h : Blend u C L) (hL : 0 ≤ L)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hs : ‖x+y‖ ≤ R) :
    ‖ray u x + ray u y - ray u (x+y)‖ ≤ L*R := by
  let D := max ‖x‖ (max ‖y‖ ‖x+y‖)
  have hD : D ≤ R := max_le hx (max_le hy hs)
  have ht := h.ray_at_radius hL (show ‖x‖ ≤ D from le_max_left _ _)
  have ht' := h.ray_at_radius hL (show ‖y‖ ≤ D from
    (le_max_left _ _).trans (le_max_right _ _))
  have ht'' := h.ray_at_radius hL (show ‖x+y‖ ≤ D from
    (le_max_right _ _).trans (le_max_right _ _))
  let a := u (Real.log D)
  rw [show ray u x + ray u y - ray u (x+y) = (ray u x-a • x) + (ray u y-a • y) -
      (ray u (x+y)-a • (x+y)) by module]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add ht ht')) ht'').trans
  have he : 2*D ≤ ‖x‖+‖y‖+‖x+y‖ := diameter_le _ _
  linarith only [mul_le_mul_of_nonneg_left he hL,mul_le_mul_of_nonneg_left hD hL]

theorem center_change (h : Blend u C L) (hL : 0 ≤ L) {e : ℝ}
    (hxy : ‖y-x‖ ≤ R) (hyz : ‖z-y‖ ≤ R) (hxz : ‖z-x‖ ≤ R)
    (hv : ‖(w-v) - ray u (y-x)‖ ≤ e) :
    ‖(w+ray u (z-y)) - (v+ray u (z-x))‖ ≤ e + L*R := by
  have hd := h.ray_defect hL hyz hxy (by rwa [sub_add_sub_cancel])
  rw [sub_add_sub_cancel] at hd
  rw [show (w+ray u (z-y)) - (v+ray u (z-x)) =
      (w-v-ray u (y-x))+(ray u (z-y)+ray u (y-x)-ray u (z-x)) by abel]
  exact (norm_add_le _ _).trans (add_le_add hv hd)

end UniqueCFT.Rigidity.Velocity.Blend
end
