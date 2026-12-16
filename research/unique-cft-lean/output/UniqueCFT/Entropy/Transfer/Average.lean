module

public import UniqueCFT.Analysis.OddsDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite observations of a column of a probability density

The weights can vanish. The observation need not be surjective. In particular,
the same finite set of thresholds works along a sequence of different grids.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open scoped Classical

variable {A P : Type*} [Fintype A]

/-- Total weight in an observation cell. -/
def cell (p : A → ℝ) (π : A → P) (i : P) : ℝ :=
  ∑ a, if π a = i then p a else 0

/-- The conditional mean, zero on empty cells. -/
def mean (p : A → ℝ) (π : A → P) (f : A → ℝ) (i : P) : ℝ :=
  cell (fun a => p a * f a) π i / cell p π i

/-- Orthogonality to all functions of the observation. -/
def Centered (p : A → ℝ) (π : A → P) (f : A → ℝ) : Prop :=
  ∀ g : P → ℝ, (∑ a, p a * f a * g (π a)) = 0

variable (p : A → ℝ) (π : A → P) (f : A → ℝ) (i : P)

lemma cell_nonneg (hp : ∀ a, 0 ≤ p a) : 0 ≤ cell p π i := by
  unfold cell
  exact Finset.sum_nonneg fun a _ => ite_nonneg (hp a) le_rfl

lemma cell_mono {p q : A → ℝ} (h : ∀ a, p a ≤ q a) :
    cell p π i ≤ cell q π i := by
  unfold cell
  refine Finset.sum_le_sum fun a _ => ?_
  split <;> simp [h]

lemma cell_const (c : ℝ) :
    cell (fun a => p a * c) π i = cell p π i * c := by
  simp [cell, Finset.sum_mul]

lemma cell_mul_obs (g : P → ℝ) :
    cell (fun a => p a * g (π a)) π i = cell p π i * g i := by
  simp only [cell, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases he : π a = i <;> simp [he]

lemma cell_sub (q : A → ℝ) :
    cell (fun a => p a - q a) π i = cell p π i - cell q π i := by
  simp only [cell, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split <;> simp

lemma cell_mul_abs_le {C : ℝ} (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, |f a| ≤ C) :
    |cell (fun a => p a * f a) π i| ≤ cell p π i * C := by
  rw [← cell_const]
  unfold cell
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split
  · rw [abs_mul, abs_of_nonneg (hp a)]
    exact mul_le_mul_of_nonneg_left (hf a) (hp a)
  · simp

lemma mean_abs_le {C : ℝ} (hp : ∀ a, 0 ≤ p a) (hC : 0 ≤ C)
    (hf : ∀ a, |f a| ≤ C) : |mean p π f i| ≤ C := by
  have h := cell_nonneg p π i hp
  rcases h.eq_or_lt with he | ht
  · simp [mean, ← he, hC]
  rw [mean, abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_comm C]
  exact cell_mul_abs_le p π f i hp hf

lemma mean_mul_cell (hp : ∀ a, 0 ≤ p a) :
    cell p π i * mean p π f i = cell (fun a => p a * f a) π i := by
  by_cases he : cell p π i = 0
  · rw [he, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    by_cases heq : π a = i
    · have h := Finset.single_le_sum (f := fun a => if π a = i then p a else 0)
          (fun b _ => ite_nonneg (hp b) le_rfl) ha
      change (if π a = i then p a else 0) ≤ cell p π i at h
      rw [he, ite_eq_left heq] at h
      simp [le_antisymm h (hp a)]
    · simp [heq]
  exact mul_div_cancel₀ _ he

variable [Fintype P]

lemma sum_cell : ∑ i, cell p π i = ∑ a, p a := by
  unfold cell
  rw [Finset.sum_comm]
  simp

lemma residual_centered (hp : ∀ a, 0 ≤ p a) :
    Centered p π (fun a => f a - mean p π f (π a)) := by
  intro g
  rw [← sum_cell _ π]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [cell_mul_obs]
  simp_rw [mul_sub, cell_sub, cell_mul_obs, mean_mul_cell p π f _ hp]
  simp

end UniqueCFT.Entropy.Transfer
end
