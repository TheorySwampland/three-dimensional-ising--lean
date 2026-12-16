module

public import UniqueCFT.Entropy.Transfer.Table
public import UniqueCFT.Entropy.Transfer.Projection
import Mathlib.Tactic.Ring

/-! Simultaneous finite partitions of both endpoints and their exact density. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Mixing
open scoped Classical

variable {A B P Q : Type*} [Fintype A] [Fintype B]

def transpose (T : A → B → ℝ) (b : B) (a : A) : ℝ := T a b

def coarse (T : A → B → ℝ) (π : A → P) (σ : B → Q) (i : P) (j : Q) : ℝ :=
  cell (fun a => cell (T a) σ j) π i

variable {T : A → B → ℝ} (π : A → P) (σ : B → Q)

lemma density_transpose (a : A) (b : B) :
    density (transpose T) b a = density T a b := by
  simp only [density, row, col, transpose, mul_comm]

lemma coarse_nonneg (hp : ∀ a b, 0 ≤ T a b) (i : P) (j : Q) :
    0 ≤ coarse T π σ i j :=
  cell_nonneg _ _ _ fun a => cell_nonneg _ _ _ (hp a)

lemma coarse_odds {C : ℝ} (ht : CrossRatioBound T C) :
    CrossRatioBound (coarse T π σ) C := by
  have hm := (ht.mapRight (fun j b => if σ b = j then 1 else 0)
      (fun _ _ => ite_nonneg zero_le_one le_rfl)).mapLeft
        (fun i a => if π a = i then 1 else 0) (fun _ _ => ite_nonneg zero_le_one le_rfl)
  simp only [ite_mul, one_mul, zero_mul] at hm
  exact hm

lemma row_coarse [Fintype Q] (T : A → B → ℝ) (i : P) :
    row (coarse T π σ) i = cell (row T) π i := by
  rw [row]
  simp only [coarse, ← cell_sum, sum_cell]
  rfl

lemma col_coarse [Fintype P] (T : A → B → ℝ) (j : Q) :
    col (coarse T π σ) j = cell (col T) σ j := by
  rw [col]
  simp only [coarse, sum_cell]
  exact (cell_sum σ j (fun b a => T a b)).symm

lemma sum_coarse [Fintype P] [Fintype Q] (T : A → B → ℝ) :
    (∑ i, ∑ j, coarse T π σ i j) = ∑ a, ∑ b, T a b := by
  change (∑ i, row (coarse T π σ) i) = _
  simp_rw [row_coarse, sum_cell, row]

lemma mean_row_density (hp : ∀ a b, 0 ≤ T a b) (a : A) (j : Q) :
    mean (col T) σ (density T a) j =
      cell (T a) σ j / row T a / cell (col T) σ j := by
  have ht := mean_density (T := transpose T) (fun b a => hp a b) σ a j
  simp_rw [density_transpose] at ht
  exact ht

lemma row_mul_mean (hp : ∀ a b, 0 ≤ T a b) (a : A) (j : Q) :
    row T a * mean (col T) σ (density T a) j =
      cell (T a) σ j / cell (col T) σ j := by
  rw [mean_row_density σ hp a]
  rcases (row_nonneg hp a).eq_or_lt with he | h
  · have hz (b : B) : T a b = 0 :=
      le_antisymm ((Finset.single_le_sum (f := T a) (fun j _ => hp a j)
        (Finset.mem_univ b)).trans he.ge) (hp a b)
    simp [cell, hz]
  rw [← mul_div_assoc, mul_div_cancel₀ _ h.ne']

theorem density_coarse [Fintype P] [Fintype Q] (hp : ∀ a b, 0 ≤ T a b) (i : P) (j : Q) :
    density (coarse T π σ) i j =
      mean (row T) π (fun a => mean (col T) σ (density T a) j) i := by
  rw [density, row_coarse, col_coarse, mean]
  simp_rw [row_mul_mean σ hp, cell_div]
  exact (by unfold coarse; ring)

end UniqueCFT.Entropy.Transfer
end
