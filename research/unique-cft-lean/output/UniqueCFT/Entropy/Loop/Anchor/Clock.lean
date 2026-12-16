module

public import UniqueCFT.Entropy.Loop.Anchor.Layout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two parallel tangents are fixed. A point strictly between
them is reached at the radius of exactly one of two tangent circles.
The common tangent at the moving junction determines the switch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Real MeasureTheory Metric

structure Bend extends Layout where
  T : ℝ
  α : ℝ
  span : X = T * sin α
  rise : Y = T * (1 - cos α)
  total : 0 < T
  sine : 0 < sin α
  cosine : 0 < cos α
  narrow : 48*d ≤ X
  flat : 4*X ≤ T
  buffer : T*δ ≤ d^2

def radiusAt (z : ℂ) : ℝ := (z.re^2 + z.im^2) / (-2*z.im)

theorem measurable_radiusAt : Measurable radiusAt := by unfold radiusAt; fun_prop

def pole (r : ℝ) : ℂ := ⟨0,-r⟩

theorem pole_dist (z : ℂ) (r : ℝ) :
    dist z (pole r)^2 - r^2 = z.re^2 + z.im^2 + 2*r*z.im := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pole]
  dsimp only
  ring

variable {z : ℂ} {r : ℝ}

theorem radiusAt_formula (hz : z.im < 0) :
    radiusAt z * (-2*z.im) = z.re^2 + z.im^2 :=
  div_mul_cancel₀ _ (ne_of_gt (by linarith only [hz] : 0 < -2*z.im))

theorem radiusAt_lt (hz : z.im < 0) (hr : 0 < r) :
    radiusAt z < r ↔ dist z (pole r) < r := by
  rw [radiusAt, div_lt_iff₀ (by linarith only [hz] : 0 < -2*z.im), ← sq_lt_sq₀ dist_nonneg hr.le]
  constructor <;> intro h <;> linarith only [h,pole_dist z r]

theorem radiusAt_eq (hz : z.im < 0) (hr : 0 < r) :
    radiusAt z = r ↔ dist z (pole r) = r := by
  rw [radiusAt,div_eq_iff (by linarith only [hz] : -2*z.im ≠ 0), ← sq_eq_sq₀ dist_nonneg hr.le]
  constructor <;> intro h <;> linarith only [h,pole_dist z r]

namespace Bend
variable (g : Bend)

def core : Set ℂ := {z | z.re ∈ Ioo 0 g.X ∧ z.im ∈ Ioo (-g.Y) 0}
def slope (z : ℂ) := (1-cos g.α)*z.re + sin g.α*z.im
def pivot (z : ℂ) := z.re * cos g.α / sin g.α - z.im
def clock (z : ℂ) := if 0 ≤ g.slope z then radiusAt z else g.T - radiusAt (g.rev z)

theorem measurable_rev : Measurable g.rev :=
  (Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_const.sub Complex.measurable_re).prodMk
      (measurable_const.sub Complex.measurable_im)))

theorem measurable_clock : Measurable g.clock :=
  Measurable.ite (measurableSet_le measurable_const
    ((measurable_const.mul Complex.measurable_re).add
      (measurable_const.mul Complex.measurable_im)))
    measurable_radiusAt (measurable_const.sub (measurable_radiusAt.comp g.measurable_rev))

theorem rev_core (hz : z ∈ g.core) : g.rev z ∈ g.core :=
  ⟨⟨sub_pos.mpr hz.1.2,sub_lt_self _ hz.1.1⟩,
    ⟨by change -g.Y < -g.Y-z.im; linarith only [hz.2.2],sub_neg.mpr hz.2.1⟩⟩

theorem slope_rev (z : ℂ) : g.slope (g.rev z) = -g.slope z := by
  simp only [slope,Layout.rev,g.span,g.rise]
  ring

theorem pivot_rev (z : ℂ) : g.pivot (g.rev z) = g.T - g.pivot z := by
  simp only [pivot,Layout.rev,g.span,g.rise]
  have hs := g.sine
  field_simp
  ring

theorem sign_identity (z : ℂ) :
    (z.re^2+z.im^2+2*g.pivot z*z.im) * sin g.α^2 =
      g.slope z * ((1 + cos g.α)*z.re - sin g.α*z.im) := by
  have hs := g.sine
  rw [pivot,slope]
  field_simp
  linear_combination z.re^2 * sin_sq_add_cos_sq g.α

theorem sign (hz : z ∈ g.core) :
    (radiusAt z ≤ g.pivot z ↔ g.slope z ≤ 0) ∧
    (g.pivot z ≤ radiusAt z ↔ 0 ≤ g.slope z) := by
  have hu : 0 < -2*z.im * sin g.α^2 :=
    mul_pos (by linarith only [hz.2.2]) (sq_pos_of_pos g.sine)
  have hv : 0 < (1 + cos g.α)*z.re - sin g.α*z.im :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg g.sine hz.2.2).trans
      (mul_pos (add_pos one_pos g.cosine) hz.1.1))
  have he : (radiusAt z - g.pivot z) * (-2*z.im * sin g.α^2) =
      g.slope z * ((1 + cos g.α)*z.re - sin g.α*z.im) := by
    rw [← sign_identity, ← mul_assoc, sub_mul,radiusAt_formula hz.2.2]
    ring
  rw [← sub_nonpos,← sub_nonneg (a := radiusAt z) (b := g.pivot z)]
  constructor
  · rw [← mul_le_mul_iff_of_pos_right hu,he,zero_mul,←zero_mul ((1 + cos g.α)*z.re - sin g.α*z.im),
      mul_le_mul_iff_of_pos_right hv,zero_mul]
  rw [← mul_nonneg_iff_of_pos_right hu,he,mul_nonneg_iff_of_pos_right hv]

theorem at_pivot (hz : z ∈ g.core) (hs : g.slope z = 0) :
    radiusAt z = g.pivot z := le_antisymm ((g.sign hz).1.mpr hs.le) ((g.sign hz).2.mpr hs.ge)

theorem clock_rev (hz : z ∈ g.core) : g.clock (g.rev z) = g.T - g.clock z := by
  rw [clock,clock,slope_rev,Layout.rev_rev]
  rcases lt_trichotomy (g.slope z) 0 with h|h|h
  · rw [ite_eq_left (neg_nonneg.mpr h.le),ite_eq_right h.not_ge,sub_sub_cancel]
  · rw [ite_eq_left (neg_nonneg.mpr h.le),ite_eq_left h.ge,
      g.at_pivot hz h,g.at_pivot (g.rev_core hz) (by rw [slope_rev,h,neg_zero]),pivot_rev]
  rw [ite_eq_right (neg_neg_of_pos h).not_ge,ite_eq_left h.le]

theorem left (hz : z ∈ g.core) (hp : g.pivot z ≤ r) :
    (g.clock z < r ↔ radiusAt z < r) ∧ (g.clock z = r ↔ radiusAt z = r) := by
  rw [clock]
  split
  · exact ⟨Iff.rfl,Iff.rfl⟩
  next h =>
    have hl := lt_of_not_ge (mt (g.sign hz).2.mp h)
    have hr := lt_of_not_ge (mt (g.sign (g.rev_core hz)).1.mp
      (show ¬ g.slope (g.rev z) ≤ 0 by rw [slope_rev,neg_nonpos]; exact h))
    rw [pivot_rev] at hr
    have hx : g.T - radiusAt (g.rev z) < r := by linarith only [hr,hp]
    exact ⟨iff_of_true hx (hl.trans_le hp),iff_of_false hx.ne (hl.trans_le hp).ne⟩

theorem right (hz : z ∈ g.core) (hp : r ≤ g.pivot z) :
    (r < g.clock z ↔ radiusAt (g.rev z) < g.T-r) ∧
    (g.clock z = r ↔ radiusAt (g.rev z) = g.T-r) := by
  have he := g.left (g.rev_core hz) (show g.pivot (g.rev z) ≤ g.T-r by
    rw [pivot_rev]; exact sub_le_sub_left hp _)
  rwa [clock_rev _ hz,sub_lt_sub_iff_left,sub_right_inj] at he

end Bend
end UniqueCFT.Entropy.Sweep.Anchor
end
