module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A straight interpolation in one physical patch. Derivatives are
required on the convex patch only. The estimates use the norm of the
chosen chart, in particular the sup norm on three coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Straight path between the two position maps. -/
def line (f g : X → X) (x : X) (t : ℝ) : X := f x + t • (g x - f x)

/-- Spatial differential along the same path. -/
def lineDeriv (A B : X → X →L[ℝ] X) (t : ℝ) (x : X) : X →L[ℝ] X :=
  A x + t • (B x - A x)

@[simp] theorem line_zero (f g : X → X) (x : X) : line f g x 0 = f x := by
  simp [line]

@[simp] theorem line_one (f g : X → X) (x : X) : line f g x 1 = g x := by
  simp [line]

theorem line_time (f g : X → X) (x : X) (t : ℝ) :
    HasDerivAt (line f g x) (g x - f x) t := by
  unfold line
  simpa only [one_smul] using
    ((hasDerivAt_id' t).smul_const (g x - f x)).const_add (f x)

/-- Pointwise differential information on one convex working domain. -/
structure Interpolation (U : Set X) (f g : X → X) (A B : X → X →L[ℝ] X) (H : ℝ) : Prop where
  convex : Convex ℝ U
  nonneg : 0 ≤ H
  first : ∀ x ∈ U, HasFDerivAt f (A x) x
  last : ∀ x ∈ U, HasFDerivAt g (B x) x
  first_id : ∀ x ∈ U, ‖A x - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 2
  last_id : ∀ x ∈ U, ‖B x - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 2
  change : ∀ x ∈ U, ‖B x - A x‖ ≤ H
  displacement : ∀ x ∈ U, ‖g x - f x‖ ≤ H

namespace Interpolation

variable {U : Set X} {f g : X → X} {A B : X → X →L[ℝ] X} {H t s : ℝ}
    {x y : X} (P : Interpolation U f g A B H)

include P

theorem derivative (t : ℝ) (hx : x ∈ U) :
    HasFDerivAt (fun y => line f g y t) (lineDeriv A B t x) x :=
  (P.first _ hx).add (((P.last _ hx).sub (P.first _ hx)).const_smul t)

theorem derivative_id (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ U) :
    ‖lineDeriv A B t x - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 2 := by
  let L := ContinuousLinearMap.id ℝ X
  have he : lineDeriv A B t x - L = (1 - t) • (A x - L) + t • (B x - L) := by
    unfold lineDeriv
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  have h₁ := mul_le_mul_of_nonneg_left (P.first_id _ hx) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (P.last_id _ hx) ht.1
  unfold L
  linarith

theorem near_id (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ U) (hy : y ∈ U) :
    ‖line f g x t - line f g y t - (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
  P.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun _ hz => (P.derivative t hz).hasFDerivWithinAt)
    (fun _ hz => P.derivative_id ht hz) hy hx

theorem upper (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ U) (hy : y ∈ U) :
    dist (line f g x t) (line f g y t) ≤ 2 * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have ha := norm_sub_le (line f g x t - line f g y t - (x-y)) (-(x-y))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ha
  linarith [P.near_id ht hx hy, norm_nonneg (x-y)]

theorem lower (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ U) (hy : y ∈ U) :
    dist x y ≤ 2 * dist (line f g x t) (line f g y t) := by
  rw [dist_eq_norm, dist_eq_norm]
  have ha := norm_sub_le (line f g x t - line f g y t)
    (line f g x t - line f g y t - (x-y))
  rw [sub_sub_cancel] at ha
  linarith [P.near_id ht hx hy]

theorem injective (ht : t ∈ Icc (0 : ℝ) 1) : InjOn (fun x => line f g x t) U := by
  intro x hx y hy he
  change line f g x t = line f g y t at he
  have h := P.lower ht hx hy
  rw [he, dist_self, mul_zero] at h
  exact dist_le_zero.mp h

theorem difference (hx : x ∈ U) (hy : y ∈ U) :
    ‖(g x - f x) - (g y - f y)‖ ≤ H * dist x y := by
  rw [dist_eq_norm]
  exact P.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((P.last _ hz).sub (P.first _ hz)).hasFDerivWithinAt)
    P.change hy hx

theorem time_displacement (hx : x ∈ U) (s t : ℝ) :
    dist (line f g x t) (line f g x s) ≤ |t - s| * H := by
  rw [dist_eq_norm, line, line, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (P.displacement _ hx) (abs_nonneg _)

end Interpolation
end UniqueCFT.Probe
end
