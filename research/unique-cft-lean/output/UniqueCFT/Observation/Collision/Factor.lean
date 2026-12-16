module

public import UniqueCFT.Observation.Collision.Kernel
public import UniqueCFT.Observation.Collision.Partner
import Mathlib.Tactic.Ring

/-!
# Factoring a fixed cluster out of the conditional moment

The raw observable on the removed coordinates is independent of every
remaining coordinate. An exact finite sum identity then reduces each
contribution to one weighted moment on the remaining labels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open Overlap
open scoped Classical

variable {B Ω X : Type*} [MeasurableSpace X] {r n m N : ℕ}

namespace Signals

variable (S : Signals Ω X)

private theorem rest_assemble (σ : Ω) (e : Fin r ⊕ Fin m ≃ Fin n)
    (y : Fin r → X) (x : Fin m → X) (I : Finset (Fin r)) (J : Finset (Fin n))
    (hl : ∀ i, e (.inl i) ∈ J ↔ i ∈ I) (hr : ∀ i, e (.inr i) ∉ J) :
    S.rest σ (assemble e y x) J = S.rest σ y I * ∏ i, S.ξ σ (x i) := by
  unfold rest
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  simp only [hl, hr, assemble_left, assemble_right, ite_false]

theorem rawD_assemble (σ : Ω) (e : Fin r ⊕ Fin m ≃ Fin n)
    (y : Fin r → X) (x : Fin m → X) (i : Fin r) :
    S.rawD σ (assemble e y x) (e (.inl i)) = S.rawD σ y i * ∏ a, S.ξ σ (x a) := by
  rw [rawD, rawD, assemble_left, S.rest_assemble σ e y x {i} _ (by simp) (by simp),
    mul_assoc]

theorem rawK_assemble (σ : Ω) (e : Fin r ⊕ Fin m ≃ Fin n)
    (y : Fin r → X) (x : Fin m → X) (i j : Fin r) :
    S.rawK σ (assemble e y x) (e (.inl i)) (e (.inl j)) =
      S.rawK σ y i j * ∏ a, S.ξ σ (x a) := by
  rw [rawK, rawK, assemble_left, assemble_left,
    S.rest_assemble σ e y x {i, j} _ (by simp) (by simp), mul_assoc]

variable [Fintype Ω] (p : B → Ω → ℝ) (v : X → ℝ)

theorem terms_D_assemble (z : B) (e : Fin r ⊕ Fin m ≃ Fin n)
    (y : Fin r → X) (x : Fin m → X) (i : Fin r) :
    (S.terms p v n).D (z, assemble e y x) (e (.inl i)) =
      weightedMoment (p z) (fun σ => S.rawD σ y i) S.ξ x := by
  simp only [terms, weightedMoment, rawD_assemble, mul_assoc]

theorem terms_K_assemble (z : B) (e : Fin r ⊕ Fin m ≃ Fin n)
    (y : Fin r → X) (x : Fin m → X) (i j : Fin r) :
    (S.terms p v n).K (z, assemble e y x) (e (.inl i)) (e (.inl j)) =
      weightedMoment (p z) (fun σ => S.rawK σ y i j) S.ξ x := by
  simp only [terms, weightedMoment, rawK_assemble, mul_assoc]

variable [PseudoMetricSpace X] (g : Geometry) {b : Branch N} {l : Fin 4 → Fin n}

/-- The local observable whose conditional expectation is estimated
by a one-, two-, or three-point inequality. -/
def observable (b : Branch N) (y : Fin b.removed → X) (σ : Ω) : ℝ :=
  if b.correction then
    (v (y b.anchor) - v (y b.partner)) * S.rawK σ y b.anchor b.partner / 2
  else
    v (y b.anchor) * (S.rawD σ y b.anchor -
      g.subtract y (S.rawK σ y) b.anchor b.partner)

theorem subtract_assemble (o : b.Ordering l m) (z : B)
    {y : Fin b.removed → X} {x : Fin m → X}
    (h : g.legal (assemble o.e y x) (l 0) (l 1) (l 2) (l 3) b) :
    g.subtract (assemble o.e y x) ((S.terms p v n).K (z, assemble o.e y x))
      (l 0) (b.fixed l b.partner) =
      weightedMoment (p z) (fun σ => g.subtract y (S.rawK σ y) b.anchor b.partner) S.ξ x := by
  have hp := Geometry.isolated_fixed_iff (l := l) h
  rw [o.fixed_assemble] at hp
  have h₁ : o.e (.inl b.anchor) = l 0 := by simp [o.left]
  by_cases hi : g.isolated y b.anchor b.partner
  · simp only [Geometry.subtract, ite_eq_left hi, ite_eq_left (hp.mpr hi)]
    rw [← h₁, ← o.left, S.terms_K_assemble]
  · simp only [Geometry.subtract, ite_eq_right hi, ite_eq_right (mt hp.mp hi)]
    simp [weightedMoment]

theorem contribution_eq (ε : ℝ) (o : b.Ordering l m) (z : B)
    {y : Fin b.removed → X} {x : Fin m → X}
    (h : g.active ε l b (assemble o.e y x)) :
    (S.terms p v n).contribution g ε (l, b) (z, assemble o.e y x) =
      |weightedMoment (p z) (S.observable v g b y) S.ξ x| := by
  have h₁ : o.e (.inl b.anchor) = l 0 := by simp [o.left]
  have ha : assemble o.e y x (l 0) = y b.anchor := by rw [← h₁, assemble_left]
  have hp : assemble o.e y x (b.fixed l b.partner) = y b.partner := by
    rw [← o.left, assemble_left]
  simp only [Terms.contribution, ite_eq_left h.1, Geometry.piece, ite_eq_left h.2,
    Geometry.magnitude, Index.owner]
  by_cases hc : b.correction
  · have hi : g.isolated (assemble o.e y x) (l 0) (l 1) := by
      cases b <;> first | exact h.2.1 | exact hc.elim
    simp only [ite_eq_left hc, Sum.elim_inr, Geometry.flux, Geometry.subtract,
      ite_eq_left hi, Function.comp_apply]
    rw [← Branch.correction_partner (l := l) hc, ha, hp, ← h₁, ← o.left,
      S.terms_K_assemble]
    congr 1
    simp only [weightedMoment, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, terms]
    exact Finset.sum_congr rfl fun σ _ => by rw [observable, ite_eq_left hc]; ring
  · simp only [ite_eq_right hc, Sum.elim_inl, Geometry.residual, Function.comp_apply]
    rw [Geometry.sum_subtract (l := l) h.2, S.subtract_assemble p v g o z h.2, ha,
      ← h₁, S.terms_D_assemble]
    congr 1
    simp only [weightedMoment, ← Finset.sum_sub_distrib, Finset.mul_sum, terms]
    exact Finset.sum_congr rfl fun σ _ => by rw [observable, ite_eq_right hc]; ring

end Signals
end UniqueCFT.Observation.Collision
end
