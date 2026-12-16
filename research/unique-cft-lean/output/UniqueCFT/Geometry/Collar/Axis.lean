module

public import UniqueCFT.Geometry.Collar.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed distance to the two radial lines. Folding the lower
half-plane first gives the same Lipschitz coordinate on both cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

structure Sector (t u : ℝ) : Prop where
  horizontal : 0 < t
  vertical : 0 < u
  unit : t^2 + u^2 = 1

def across (t u : ℝ) (z : ℂ) := t*|z.im| - u*z.re

def along (t u : ℝ) (z : ℂ) := t*z.re + u*|z.im|

variable {t u : ℝ} {z w : ℂ}

namespace Sector
variable (g : Sector t u)
include g

theorem t_le : t ≤ 1 := by nlinarith only [g.unit,sq_nonneg u]
theorem u_le : u ≤ 1 := by nlinarith only [g.unit,sq_nonneg t]

theorem radial (z : ℂ) : across t u z ^ 2 + along t u z ^ 2 = ‖z‖^2 := by
  calc
    _ = (t^2 + u^2) * (z.re^2 + |z.im|^2) := by unfold across along; ring
    _ = _ := by rw [g.unit,one_mul,sq_abs,Complex.sq_norm,Complex.normSq_apply]; ring

theorem vertical_coord (z : ℂ) : t*across t u z + u*along t u z = |z.im| := by
  calc
    _ = (t^2+u^2)*|z.im| := by unfold across along; ring
    _ = _ := by rw [g.unit,one_mul]

theorem horizontal_coord (z : ℂ) : t*along t u z - u*across t u z = z.re := by
  calc
    _ = (t^2+u^2)*z.re := by unfold across along; ring
    _ = _ := by rw [g.unit,one_mul]

theorem lip (z w : ℂ) : |across t u z - across t u w| ≤ dist z w := by
  have h₀ : |(|z.im|-|w.im|)| ≤ |z.im-w.im| := abs_abs_sub_abs_le_abs_sub _ _
  have h₁ : (|z.im|-|w.im|)^2 ≤ (z.im-w.im)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  apply le_of_sq_le_sq _ dist_nonneg
  rw [sq_abs,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  calc
    _ ≤ (across t u z - across t u w)^2 + (along t u z - along t u w)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (t^2+u^2)*((z.re-w.re)^2 + (|z.im|-|w.im|)^2) := by unfold across along; ring
    _ ≤ _ := by rw [g.unit,one_mul]; linarith only [h₁]

theorem sign_identity (z : ℂ) :
    across t u z * (t*|z.im| + u*z.re) = (t*‖z‖)^2 - z.re^2 := by
  calc
    _ = t^2*(z.re^2+|z.im|^2)-(t^2+u^2)*z.re^2 := by unfold across; ring
    _ = _ := by rw [g.unit,sq_abs,mul_pow,Complex.sq_norm,Complex.normSq_apply]; ring

theorem positive (hz : z ≠ 0) (he : dir z < t) : 0 < across t u z := by
  rcases lt_or_ge z.re 0 with hr|hr
  · exact sub_pos.mpr ((mul_neg_of_pos_of_neg g.vertical hr).trans_le
      (mul_nonneg g.horizontal.le (abs_nonneg _)))
  have h := (div_lt_iff₀ (norm_pos_iff.mpr hz)).mp he
  have hp := sub_pos.mpr (pow_lt_pow_left₀ h hr (by decide : (2:ℕ) ≠ 0))
  rw [← g.sign_identity] at hp
  exact pos_of_mul_pos_left hp (add_nonneg (mul_nonneg g.horizontal.le (abs_nonneg _))
    (mul_nonneg g.vertical.le hr))

theorem negative (hz : z ≠ 0) (he : t < dir z) : across t u z < 0 := by
  have h := (lt_div_iff₀ (norm_pos_iff.mpr hz)).mp he
  have hn := mul_nonneg g.horizontal.le (norm_nonneg z)
  have hp := sub_neg.mpr (pow_lt_pow_left₀ h hn (by decide : (2:ℕ) ≠ 0))
  rw [← g.sign_identity] at hp
  exact neg_of_mul_neg_left hp (add_nonneg (mul_nonneg g.horizontal.le (abs_nonneg _))
    (mul_nonneg g.vertical.le (hn.trans h.le)))

end Sector
end UniqueCFT.Geometry.Collar.Band
end
