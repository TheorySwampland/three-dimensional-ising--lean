module

public import UniqueCFT.Geometry.Wedge.Flow
import Mathlib.Tactic.Linarith

/-!
# Extending a group-valued semigroup

Strictly positive parameters suffice to construct a genuine real
one-parameter group. A large common translation of all time arguments
avoids any topology or endpoint convention.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

variable {G : Type*} [Group G] {f : ℝ → G}

/-- Additivity under multiplication is required only on the open ray. -/
def RayLaw (f : ℝ → G) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → f (x+y) = f x * f y

namespace RayLaw

def extend (f : ℝ → G) (x : ℝ) : G :=
  f (x + (|x| + 1)) * (f (|x| + 1))⁻¹

variable (h : RayLaw f)
include h

private theorem translated (x y : ℝ) (hy : 0 < y) (hp : 0 < x+y) :
    extend f x * f y = f (x+y) := by
  have ha : 0 < |x| + 1 := by linarith [abs_nonneg x]
  have hx : 0 < x + (|x| + 1) := by linarith [neg_le_abs x]
  apply mul_right_cancel (b := f (|x| + 1))
  rw [mul_assoc, ← h _ _ hy ha, add_comm y, h _ _ ha hy, ← mul_assoc,
    extend, inv_mul_cancel_right, ← h _ _ hx hy, ← h _ _ hp ha]
  exact congrArg f (by linarith)

private theorem add (x y : ℝ) : extend f (x+y) = extend f x * extend f y := by
  let t := |x| + |y| + 1
  have ht : 0 < t := by unfold t; linarith [abs_nonneg x, abs_nonneg y]
  have hy : 0 < y+t := by unfold t; linarith [abs_nonneg x, neg_le_abs y]
  have hx : 0 < x+y+t := by unfold t; linarith [neg_le_abs x, neg_le_abs y]
  apply mul_right_cancel (b := f t)
  rw [h.translated _ _ ht hx, mul_assoc, h.translated _ _ ht hy, add_assoc]
  exact (h.translated _ _ hy (by rwa [← add_assoc])).symm

/-- Extend the positive parameter, then reverse it. -/
def reverse (h : RayLaw f) : Flow G where
  atTime t := extend f (-t)
  add s t := by rw [neg_add, h.add]

theorem reverse_neg {x : ℝ} (hx : 0 < x) : h.reverse (-x) = f x := by
  change extend f (- -x) = f x
  have ha : 0 < |x| + 1 := by linarith [abs_nonneg x]
  rw [neg_neg, extend, h _ _ hx ha, mul_inv_cancel_right]

end RayLaw

/-- Equality on the negative ray determines the full group. -/
theorem flow_ext_neg {A B : Flow G} (h : ∀ x : ℝ, 0 < x → A (-x) = B (-x)) : A = B := by
  apply Flow.ext
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa only [neg_neg] using h (-t) (neg_pos.mpr ht)
  · rw [A.zero,B.zero]
  · exact inv_injective (by simpa only [Flow.neg] using h t ht)

end UniqueCFT.Modular.Inclusion
end
