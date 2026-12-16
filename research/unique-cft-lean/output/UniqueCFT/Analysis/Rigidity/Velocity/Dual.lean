module

public import UniqueCFT.Analysis.Rigidity.Velocity.Separation
public import UniqueCFT.Analysis.Rigidity.Velocity.Constraints
public import UniqueCFT.Analysis.Rigidity.Velocity.Force
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Infeasibility along a finite path yields nonnegative edge,
gradient and radial multipliers. Their forces nearly balance in
the weighted sum of norms dual to the velocity constraints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {F : E → ℝ} {C : ℝ} {n : ℕ}

private def pad (w : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then w ⟨i,h⟩ else 0

private theorem pad_nonneg {w : Fin n → ℝ} (h : ∀ i, 0 ≤ w i) (i : ℕ) : 0 ≤ pad w i := by
  rw [pad]
  split
  · exact h _
  exact le_rfl

private theorem pad_ge (w : Fin n → ℝ) (i : ℕ) (hi : n ≤ i) : pad w i = 0 :=
  dite_eq_right (not_lt.mpr hi)

private theorem pad_sum (w : Fin n → ℝ) (f : ℕ → ℝ) :
    (∑ i : Fin n, w i * f i.val) = ∑ i ∈ range n, pad w i * f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [pad]

private theorem pairing (F : E → ℝ) (p V : ℕ → E) (w : Tests n → ℝ) :
    let l := pad (fun i : Fin n => w (.inl i))
    let b := pad (fun i : Fin (n+1) => w (.inr (.inl i)))
    let a := pad (fun i : Fin (n+1) => w (.inr (.inr i)))
    (∑ i, w i * checks F p V n i) =
      (∑ i ∈ range (n+1), ⟪force F p l b a i,V i⟫) +
      ((∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) +
        (∑ i ∈ range (n+1), a i * ‖p i‖^2))/2 := by
  dsimp only
  simp only [Fintype.sum_sum_type,checks]
  rw [pad_sum (fun i : Fin n => w (.inl i)) (fun i =>
      ⟪p (i+1)-p i,V (i+1)-V i⟫ + ‖p (i+1)-p i‖^2/2),
    pad_sum (fun i : Fin (n+1) => w (.inr (.inl i))) (fun i => fderiv ℝ F (p i) (V i)),
    pad_sum (fun i : Fin (n+1) => w (.inr (.inr i))) (fun i => ⟪p i,V i⟫ + ‖p i‖^2/2),
    force_sum F p _ _ (pad_ge _ n le_rfl) V]
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div]
  ring

theorem dual (hC : 0 ≤ C) (h : ¬Chain.Speed S F C) :
    ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ S) ∧
      (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
      C * (∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖) <
        ((∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) +
          (∑ i ∈ range (n+1), a i * ‖p i‖^2))/2 := by
  obtain ⟨m,p,hp,he⟩ := failure h
  obtain ⟨w,hw,hu⟩ := positive_separator (checks_convex F p m C) (checks_compact F p m C) he
  let l := pad (fun i : Fin m => w (.inl i))
  let b := pad (fun i : Fin (m+1) => w (.inr (.inl i)))
  let a := pad (fun i : Fin (m+1) => w (.inr (.inr i)))
  refine ⟨m,p,l,b,a,hp,pad_nonneg (fun i => hw (.inl i)),pad_ge _,
    pad_nonneg (fun i => hw (.inr (.inl i))),pad_nonneg (fun i => hw (.inr (.inr i))),?_⟩
  obtain ⟨V,hV,hmin⟩ := force_min hC p (force F p l b a)
  have ht := hu _ ⟨V,available_iff.mpr hV,rfl⟩
  rw [pairing] at ht
  rw [← sub_pos,sub_eq_add_neg,add_comm,← hmin]
  exact ht

end UniqueCFT.Rigidity.Velocity
end
