module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Commute.Basic

/-!
# One-parameter groups on one side of the identity

When the pointwise product agrees with a third group on negative times,
the two motions commute at every pair of parameters. No regularity is
needed for this step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

/-- A one-parameter group, recording only its algebraic structure. -/
structure Flow (G : Type*) [Group G] where
  atTime : ℝ → G
  add : ∀ s t, atTime (s + t) = atTime s * atTime t

variable {G : Type*} [Group G]

instance : CoeFun (Flow G) fun _ => ℝ → G := ⟨Flow.atTime⟩

namespace Flow

@[ext] theorem ext {A B : Flow G} (h : ∀ t, A t = B t) : A = B := by
  cases A
  cases B
  congr
  exact funext h

@[simp] theorem zero (A : Flow G) : A 0 = 1 := by
  have he := A.add 0 0
  rw [zero_add] at he
  exact (mul_left_cancel (show A 0 * A 0 = A 0 * 1 from he.symm.trans (mul_one _).symm))

@[simp] theorem neg (A : Flow G) (t : ℝ) : A (-t) = (A t)⁻¹ := by
  apply mul_left_cancel (a := A t)
  rw [← A.add, add_neg_cancel, A.zero, mul_inv_cancel]

theorem commute (A : Flow G) (x y : ℝ) : Commute (A x) (A y) := by
  show A x * A y = A y * A x
  rw [← A.add, ← A.add, add_comm]

def conj (g : G) (A : Flow G) : Flow G where
  atTime t := g * A t * g⁻¹
  add s t := by rw [A.add]; simp [mul_assoc]

def scale (A : Flow G) (a : ℝ) : Flow G where
  atTime t := A (a * t)
  add s t := by rw [mul_add, A.add]

def trivial (G : Type*) [Group G] : Flow G where
  atTime _ := 1
  add _ _ := (one_mul 1).symm

private theorem commute_nonpos {A B C : Flow G}
    (h : ∀ t : ℝ, t ≤ 0 → C t = A t * B t) {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    Commute (A s) (B t) := by
  have he := h (t+s) (add_nonpos ht hs)
  rw [C.add, A.add, B.add, h t ht, h s hs] at he
  simp only [mul_assoc] at he
  have h₁ := mul_left_cancel he
  rw [← mul_assoc, ← mul_assoc] at h₁
  exact (mul_right_cancel h₁).symm

theorem commute_of_nonpos {A B C : Flow G}
    (h : ∀ t : ℝ, t ≤ 0 → C t = A t * B t) (s t : ℝ) :
    Commute (A s) (B t) := by
  have e (s : ℝ) (hs : s ≤ 0) : Commute (A s) (B t) := by
    rcases le_total t 0 with ht | ht
    · exact commute_nonpos h hs ht
    · simpa using (commute_nonpos h hs (neg_nonpos.mpr ht)).inv_right
  rcases le_total s 0 with hs | hs
  · exact e s hs
  · simpa using (e (-s) (neg_nonpos.mpr hs)).inv_left

theorem product_of_nonpos {A B C : Flow G}
    (h : ∀ t : ℝ, t ≤ 0 → C t = A t * B t) (t : ℝ) :
    C t = A t * B t := by
  rcases le_total t 0 with ht | ht
  · exact h _ ht
  · have he := h (-t) (neg_nonpos.mpr ht)
    rw [neg, neg, neg, ← mul_inv_rev, ← (commute_of_nonpos h t t).eq] at he
    exact inv_injective he

end Flow
end UniqueCFT.Geometry.Wedge
end
