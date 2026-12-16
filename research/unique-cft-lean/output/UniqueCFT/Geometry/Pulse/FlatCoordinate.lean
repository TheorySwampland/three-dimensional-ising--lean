module

public import UniqueCFT.Geometry.Pulse.Flat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two real coefficients of an affine height function give
the shear, vertical shift and positive boost in null coordinates.
A strict bound on the slope is exactly what makes the boost real. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Flat

open Wedge Set

theorem linear_coordinates (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = L 1 * z.re + L Complex.I * z.im := by
  have he : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  conv_lhs => rw [he]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm z.re, mul_comm z.im]

variable (a : Flat)

def shear : ℝ := a.linear 1 / (1 - a.linear Complex.I)
def level : ℝ := 2 * a.shift / (1 - a.linear Complex.I)
def slope : ℝ := (1 + a.linear Complex.I) / (1 - a.linear Complex.I)
def rapidityScale : ℝ := Real.sqrt (a.slope - a.shear^2)

theorem norm_coefficients (ha : ‖a.linear‖ < 1) :
    a.linear 1 ^ 2 + a.linear Complex.I ^ 2 < 1 := by
  let z : ℂ := ⟨a.linear 1, a.linear Complex.I⟩
  have he : ‖z‖^2 = a.linear 1 ^ 2 + a.linear Complex.I ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, sq]
  have hz : a.linear z = ‖z‖^2 := by
    rw [linear_coordinates, he]
    simp only [z, sq]
  rw [← he]
  by_cases h : z = 0
  · simp [h]
  have ht := (a.linear.le_opNorm z).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) ha)
  rw [hz, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at ht
  have hl : ‖z‖ < 1 := by nlinarith only [ht]
  exact ht.trans hl

theorem denominator_pos (ha : ‖a.linear‖ < 1) : 0 < 1 - a.linear Complex.I := by
  nlinarith only [a.norm_coefficients ha, sq_nonneg (a.linear 1),
    sq_nonneg (a.linear Complex.I - 1)]

theorem radicand_pos (ha : ‖a.linear‖ < 1) : 0 < a.slope - a.shear^2 := by
  have hp := a.denominator_pos ha
  unfold slope shear
  rw [sub_pos, div_pow, div_lt_div_iff₀ (sq_pos_of_pos hp) hp, sq (1 - _), ← mul_assoc]
  exact (mul_lt_mul_iff_left₀ hp).mpr (by nlinarith only [a.norm_coefficients ha])

theorem scale_pos (ha : ‖a.linear‖ < 1) : 0 < a.rapidityScale :=
  Real.sqrt_pos.mpr (a.radicand_pos ha)

theorem slope_eq (ha : ‖a.linear‖ < 1) : a.slope = a.rapidityScale^2 + a.shear^2 := by
  rw [rapidityScale, Real.sq_sqrt (a.radicand_pos ha).le, sub_add_cancel]

/-- In null coordinates q = y - t, v = y + t, a spacelike graph
is solved uniquely for v as a function of q and x. -/
theorem graph_iff (ha : ‖a.linear‖ < 1) (p : Point) :
    p ∈ a.graph ↔ p.2.2 = a.slope * p.1 + 2 * a.shear * p.2.1 + a.level := by
  have hp := a.denominator_pos ha
  change a.linear (position p) + a.shift = time p ↔ _
  rw [linear_coordinates]
  simp only [position, time, slope, shear, level]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem graph_injective {a b : Flat} (h : a.graph ⊆ b.graph) : a = b := by
  apply ext_height
  funext z
  let p := ofSpaceTime (a.height z) z.im z.re
  have he : position p = z := Complex.ext rfl (by unfold position p ofSpaceTime; dsimp; ring)
  have ht : time p = a.height z := by unfold time p ofSpaceTime; dsimp; ring
  have hu : b.height (position p) = time p := h
    (show p ∈ a.graph from show a.height (position p) = time p by rw [he, ht])
  exact (by rwa [he, ht, eq_comm] at hu)

end UniqueCFT.Geometry.Pulse.Flat
end
