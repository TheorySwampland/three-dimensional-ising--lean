module

public import UniqueCFT.Entropy.Transfer.Average
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Orthogonal decomposition of finite weighted errors, including null cells. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open scoped Classical

variable {A P : Type*} [Fintype A]
    (p : A → ℝ) (π : A → P) (f g : A → ℝ) (i : P)

lemma cell_div (r : ℝ) :
    cell (fun a => p a / r) π i = cell p π i / r := by
  simp only [cell, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  split <;> simp

lemma mean_sub :
    mean p π (fun a => f a - g a) i = mean p π f i - mean p π g i := by
  simp_rw [mean, mul_sub, cell_sub, sub_div]

lemma cell_sum {B : Type*} [Fintype B] (F : A → B → ℝ) :
    cell (fun a => ∑ b, F a b) π i = ∑ b, cell (fun a => F a b) π i := by
  unfold cell
  rw [Finset.sum_comm (s := Finset.univ (α := B))]
  refine Finset.sum_congr rfl fun a _ => ?_
  split <;> simp_all

lemma cell_swap {B Q : Type*} [Fintype B] (F : A → B → ℝ) (σ : B → Q) (j : Q) :
    cell (fun a => cell (F a) σ j) π i =
      cell (fun b => cell (fun a => F a b) π i) σ j := by
  unfold cell
  calc
    _ = ∑ a, ∑ b, if π a = i ∧ σ b = j then F a b else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : π a = i <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : σ b = j <;> simp [h]

variable [Fintype P]

lemma error_decomposition (hp : ∀ a, 0 ≤ p a) (u : P → ℝ) :
    (∑ a, p a * (f a - u (π a)) ^ 2) =
      (∑ a, p a * (f a - mean p π f (π a)) ^ 2) +
      ∑ a, p a * (mean p π f (π a) - u (π a)) ^ 2 := by
  have hz := residual_centered p π f hp (fun j => 2 * (mean p π f j - u j))
  rw [← add_zero (_ + _), ← hz, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma mean_square_le (hp : ∀ a, 0 ≤ p a) :
    (∑ a, p a * (mean p π f (π a)) ^ 2) ≤ ∑ a, p a * f a ^ 2 := by
  have h := error_decomposition p π f hp (fun _ => 0)
  simp only [sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _))

lemma mean_contract (hp : ∀ a, 0 ≤ p a) :
    (∑ a, p a * (mean p π f (π a) - mean p π g (π a)) ^ 2) ≤
      ∑ a, p a * (f a - g a) ^ 2 := by
  simp_rw [← mean_sub]
  exact mean_square_le p π _ hp

end UniqueCFT.Entropy.Transfer
end
