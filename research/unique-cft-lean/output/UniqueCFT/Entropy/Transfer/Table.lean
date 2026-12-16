module

public import UniqueCFT.Entropy.Transfer.Column
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Finite probability tables and a separating observation

The endpoint kernels use the actual marginals. An odds bound at the
intermediate surface propagates to the endpoints by a nonnegative linear map.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Mixing
open scoped Classical

variable {A H B P : Type*} [Fintype A] [Fintype H] [Fintype B]

def row (T : A → B → ℝ) (a : A) : ℝ := ∑ b, T a b

def col (T : A → B → ℝ) (b : B) : ℝ := ∑ a, T a b

/-- Density relative to the product of the two marginals. -/
def density (T : A → B → ℝ) (a : A) (b : B) : ℝ := T a b / (row T a * col T b)

/-- Factorization of the endpoint law through a separating observation. -/
def Markov (T : A → B → ℝ) (J : A → H → ℝ) (Q : H → B → ℝ) : Prop :=
  ∀ a b, T a b = ∑ h, J a h * Q h b / row Q h

variable {T : A → B → ℝ} {J : A → H → ℝ} {Q : H → B → ℝ} {C : ℝ}

omit [Fintype A] in
lemma row_nonneg (hp : ∀ a b, 0 ≤ T a b) (a : A) : 0 ≤ row T a :=
  Finset.sum_nonneg fun b _ => hp a b

omit [Fintype B] in
lemma col_nonneg (hp : ∀ a b, 0 ≤ T a b) (b : B) : 0 ≤ col T b :=
  Finset.sum_nonneg fun a _ => hp a b

lemma density_abs_le (hp : ∀ a b, 0 ≤ T a b) (h1 : (∑ a, ∑ b, T a b) = 1)
    (hC : 0 ≤ C) (ht : CrossRatioBound T C) (a : A) (b : B) :
    |density T a b| ≤ C := by
  have hn := mul_nonneg (row_nonneg hp a) (col_nonneg hp b)
  rcases hn.eq_or_lt with he | h
  · simp [density, ← he, hC]
  rw [density, abs_of_nonneg (div_nonneg (hp a b) hn), div_le_iff₀ h]
  simpa only [h1, mul_one, row, col] using ht.entry_upper a b

lemma row_mul_density (hp : ∀ a b, 0 ≤ T a b) (a : A) (b : B) :
    row T a * density T a b = T a b / col T b := by
  rcases (row_nonneg hp a).eq_or_lt with he | h
  · have hle : T a b ≤ row T a :=
      Finset.single_le_sum (f := T a) (fun j _ => hp a j) (Finset.mem_univ b)
    rw [← he, zero_mul, le_antisymm (hle.trans he.ge) (hp a b), zero_div]
  rw [density, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ h.ne']

omit [Fintype A] in
lemma Markov.odds (hm : Markov T J Q) (hj : ∀ a h, 0 ≤ J a h) (hq : ∀ h b, 0 ≤ Q h b)
    (ht : CrossRatioBound Q C) : CrossRatioBound T C := by
  have he : T = fun a b => ∑ h, (J a h / row Q h) * Q h b := by
    funext a b
    rw [hm a b]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [he]
  exact ht.mapLeft _ fun a h => div_nonneg (hj a h) (row_nonneg hq h)

lemma Markov.through (hm : Markov T J Q) (hp : ∀ a b, 0 ≤ T a b)
    (hc : ∀ b, col T b = col Q b) (b : B) :
    Through (row T) J (fun a => density T a b) (fun h => density Q h b) := by
  intro a
  rw [row_mul_density hp, hm a b, Finset.sum_div, hc b]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold density
  ring

lemma mean_density (hp : ∀ a b, 0 ≤ T a b) (π : A → P) (b : B) (i : P) :
    mean (row T) π (fun a => density T a b) i =
      cell (fun a => T a b) π i / col T b / cell (row T) π i := by
  simp only [mean, row_mul_density hp, cell, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

variable [Fintype P] {π : A → P} {ε : ℝ}

/-- The finite bound needs just one odds estimate between the separator
and the far block. The far block may have arbitrarily small atoms. -/
theorem Markov.column_error_le (hm : Markov T J Q)
    (hp : ∀ a b, 0 ≤ T a b) (hj : ∀ a h, 0 ≤ J a h) (hq : ∀ h b, 0 ≤ Q h b)
    (h1 : (∑ a, ∑ b, T a b) = 1) (h2 : (∑ h, ∑ b, Q h b) = 1)
    (hc : ∀ b, col T b = col Q b)
    (hC : 0 < C) (ht : CrossRatioBound Q C) (hb : TestBound (row T) J π ε) (b : B) :
    columnError (row T) π (fun a => density T a b) ≤ 2 * C ^ 2 * ε :=
  hb.column_error_le (row_nonneg hp) (hm.through hp hc b) hC
    (fun a => density_abs_le hp h1 hC.le (hm.odds hj hq ht) a b)
    (fun h => density_abs_le hq h2 hC.le ht h b)

end UniqueCFT.Entropy.Transfer
end
