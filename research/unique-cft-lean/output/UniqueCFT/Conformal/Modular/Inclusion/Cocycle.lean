module

public import UniqueCFT.Conformal.Modular.Inclusion.Extend
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The affine group from one boundary identity

For two flows M and N, suppose the relative motion at time
−log(1+x) is a dilation of its value at −log 2. The cocycle identity
at x/(1+y) and y gives the additive group law immediately, with no
limit of the relative motion at infinite time.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

namespace Cocycle

variable {G : Type*} [Group G] (M N : Flow G)

def ratio (s : ℝ) : G := N (-s) * M s

def ray (x : ℝ) : G :=
  N (Real.log x) * ratio M N (-Real.log 2) * N (-Real.log x)

/-- The only analytic input to the affine group calculation. -/
def Boundary : Prop := ∀ x : ℝ, 0 < x → ratio M N (-Real.log (1+x)) = ray M N x

theorem ratio_add (s t : ℝ) :
    ratio M N (s+t) = N (-t) * ratio M N s * N t * ratio M N t := by
  unfold ratio
  rw [neg_add, add_comm (-s), N.add, M.add, mul_assoc _ (N t),
    ← mul_assoc (N t), ← N.add t (-t), add_neg_cancel, N.zero, one_mul]
  simp only [mul_assoc]

theorem ray_scale {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    N (Real.log r) * ray M N x * N (-Real.log r) = ray M N (r*x) := by
  unfold ray
  rw [Real.log_mul hr.ne' hx.ne', N.add, neg_add, add_comm (-Real.log r), N.add]
  simp only [mul_assoc]

variable {M N} (h : Boundary M N)
include h

theorem ray_law : RayLaw (ray M N) := by
  intro x y hx hy
  have hp : 0 < 1+y := by linarith
  have hz := div_pos hx hp
  have hl : -Real.log (1 + (x+y)) = -Real.log (1 + x/(1+y)) + -Real.log (1+y) := by
    rw [← neg_add, ← Real.log_mul (by positivity) hp.ne']
    congr 2
    field_simp
    ring
  rw [← h _ (add_pos hx hy), hl, ratio_add, h _ hz, h _ hy, neg_neg,
    ray_scale M N hp hz, mul_div_cancel₀ _ hp.ne']

/-- A flow whose negative ray is the chosen family of conjugates. -/
def shift (h : Boundary M N) : Flow G := (ray_law h).reverse

theorem shift_neg {x : ℝ} (hx : 0 < x) : shift h (-x) = ray M N x :=
  (ray_law h).reverse_neg hx

theorem shift_base : shift h (-1) = ratio M N (-Real.log 2) := by
  rw [shift_neg h zero_lt_one, ray, Real.log_one, neg_zero, N.zero, one_mul, mul_one]

theorem scale_right {r : ℝ} (hr : 0 < r) (t : ℝ) :
    N (Real.log r) * shift h t = shift h (r*t) * N (Real.log r) := by
  have he : Flow.conj (N (Real.log r)) (shift h) = Flow.scale (shift h) r := by
    refine flow_ext_neg (fun x hx => ?_)
    change N (Real.log r) * shift h (-x) * (N (Real.log r))⁻¹ = shift h (r * -x)
    rw [mul_neg, shift_neg h hx, shift_neg h (mul_pos hr hx), ← N.neg, ray_scale M N hr hx]
  have ha := congrArg (fun D : Flow G => D t) he
  change N (Real.log r) * shift h t * (N (Real.log r))⁻¹ = shift h (r*t) at ha
  exact mul_inv_eq_iff_eq_mul.mp ha

theorem scale_right_exp (s t : ℝ) :
    N s * shift h t = shift h (Real.exp s*t) * N s := by
  simpa only [Real.log_exp] using scale_right h (Real.exp_pos s) t

theorem ratio_nonpos {s : ℝ} (hs : 0 < s) :
    ratio M N (-s) = shift h (1 - Real.exp s) := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have he := h _ hp
  rw [show 1 + (Real.exp s - 1) = Real.exp s by ring, Real.log_exp] at he
  rw [he, ← shift_neg h hp, neg_sub]

theorem conjugate : M = Flow.conj (shift h (-1)) N := by
  refine flow_ext_neg fun t ht => ?_
  change M (-t) = shift h (-1) * N (-t) * (shift h (-1))⁻¹
  apply mul_left_cancel (a := N t)
  have he := ratio_nonpos h ht
  rw [ratio, neg_neg] at he
  rw [he, ← mul_assoc, ← mul_assoc, scale_right_exp h, mul_assoc _ (N t), ← N.add,
    add_neg_cancel, N.zero, mul_one, ← (shift h).neg, ← (shift h).add]
  congr 1
  ring

theorem intertwine (t : ℝ) :
    shift h 1 * M t = N t * shift h 1 := by
  have he := congrArg (fun D : Flow G => D t) (conjugate h)
  change M t = shift h (-1) * N t * (shift h (-1))⁻¹ at he
  rw [he, (shift h).neg, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

theorem ratio_all (t : ℝ) : ratio M N t = shift h (1 - Real.exp (-t)) := by
  apply mul_left_cancel (a := shift h (Real.exp (-t)))
  rw [ratio, ← mul_assoc, ← mul_one (Real.exp (-t)), ← scale_right_exp h, mul_assoc,
    intertwine h, ← mul_assoc, ← N.add, neg_add_cancel, N.zero, one_mul, ← (shift h).add]
  congr 1
  ring

theorem scale {r : ℝ} (hr : 0 < r) (t : ℝ) :
    M (Real.log r) * shift h t = shift h (r*t) * M (Real.log r) := by
  apply mul_left_cancel (a := shift h 1)
  rw [← mul_assoc, intertwine h, mul_assoc, ((shift h).commute 1 t).eq,
    ← mul_assoc, scale_right h hr, mul_assoc, ← intertwine h, ← mul_assoc,
    ← mul_assoc, ((shift h).commute 1 (r*t)).eq]

end Cocycle

end UniqueCFT.Modular.Inclusion
end
