module

public import UniqueCFT.Observation.Collision.Conditional
import Mathlib.Tactic.Ring

/-!
# Conditional moment differences

The derivative at one label replaces its signal by a difference. The
pair counterterm replaces two labels by the corresponding derivative
of the reference pair. Both operations are finite spin averages.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open Overlap

/-- Signal, single-site derivative, and reference pair derivative for one
coordinate direction. -/
structure Signals (Ω X : Type*) where
  ξ : Ω → X → ℝ
  delta : Ω → X → ℝ
  pair : X → X → ℝ

namespace Signals

variable {B Ω X : Type*} {n : ℕ} (S : Signals Ω X)

/-- Product of all signal factors except those removed in `I`. -/
def rest (σ : Ω) (x : Fin n → X) (I : Finset (Fin n)) : ℝ :=
  ∏ i, if i ∈ I then 1 else S.ξ σ (x i)

/-- Difference before taking the conditional spin average. -/
def rawD (σ : Ω) (x : Fin n → X) (i : Fin n) : ℝ :=
  S.delta σ (x i) * S.rest σ x {i}

/-- Counterterm before taking the conditional spin average. -/
def rawK (σ : Ω) (x : Fin n → X) (i j : Fin n) : ℝ :=
  S.pair (x i) (x j) * S.rest σ x {i, j}

/-- Signals with the centered shift by `u`, divided by the scalar step. -/
def of_shift [AddCommGroup X] (ξ : Ω → X → ℝ) (h : ℝ) (u : X)
    (k : X → X → ℝ) : Signals Ω X where
  ξ := ξ
  delta σ z := (ξ σ (z + u) - ξ σ (z - u)) / (2 * h)
  pair := k

variable [Fintype Ω] (p : B → Ω → ℝ) (v : X → ℝ)

/-- Conditional quantities entering the transport derivative. -/
def terms (n : ℕ) : Terms B X n where
  v := v
  D z i := ∑ σ, p z.1 σ * S.rawD σ z.2 i
  K z i j := ∑ σ, p z.1 σ * S.rawK σ z.2 i j

theorem terms_skew (hk : ∀ x y, S.pair x y = -S.pair y x)
    (z : B × (Fin n → X)) (i j : Fin n) :
    (S.terms p v n).K z i j = -(S.terms p v n).K z j i := by
  simp only [terms, rawK, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hk (z.2 i) (z.2 j), Finset.pair_comm, neg_mul, mul_neg]

omit [Fintype Ω] in
private theorem prod_shift {σ : Ω} {x y : Fin n → X} {i : Fin n}
    (he : ∀ j, j ≠ i → y j = x j) :
    (∏ j, S.ξ σ (y j)) = S.ξ σ (y i) * S.rest σ x {i} := by
  calc
    _ = ∏ j, (if j = i then S.ξ σ (y i) else 1) *
        (if j ∈ ({i} : Finset _) then 1 else S.ξ σ (x j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, he j hj]
    _ = _ := by rw [Finset.prod_mul_distrib, rest]; simp

/-- The inserted derivative is exactly a centered difference of the
unweighted conditional moment. This also holds at step zero in Lean's
total division convention. -/
theorem of_shift_derivative [AddCommGroup X] (ξ : Ω → X → ℝ) (h : ℝ)
    (u : X) (k : X → X → ℝ) (b : B) (x : Fin n → X) (i : Fin n) :
    ((of_shift ξ h u k).terms p v n).D (b, x) i =
      (weightedMoment (p b) (fun _ => 1) ξ (x + Pi.single i u : Fin n → X) -
        weightedMoment (p b) (fun _ => 1) ξ (x - Pi.single i u : Fin n → X)) / (2 * h) := by
  let S := of_shift ξ h u k
  have ha : ∀ j, j ≠ i → (x + Pi.single i u : Fin n → X) j = x j := by
    intro j hj
    simp [Pi.single_eq_of_ne hj]
  have hs : ∀ j, j ≠ i → (x - Pi.single i u : Fin n → X) j = x j := by
    intro j hj
    simp [Pi.single_eq_of_ne hj]
  simp only [terms]
  rw [weightedMoment, weightedMoment, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h₁ := S.prod_shift (σ := σ) ha
  have h₂ := S.prod_shift (σ := σ) hs
  simp only [S, of_shift] at h₁ h₂
  rw [h₁, h₂, rawD]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, of_shift]
  ring

end Signals
end UniqueCFT.Observation.Collision
end
