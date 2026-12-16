module

public import UniqueCFT.Entropy.Transfer.Pattern
import Mathlib.Tactic.Ring

/-!
# Letting the inner test depend on a remote configuration

Separate the intermediate surface from the exterior by a second gap.
The density column of the surface against each fixed exterior pattern is
a uniformly bounded surface test. This turns a two-test estimate into an
estimate for arbitrary joint dependence on the inner and exterior blocks.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Mixing MeasureTheory

variable {A H B : Type*} [Fintype A] [Fintype H] [Fintype B]
    {T : A → B → ℝ} {J : A → H → ℝ} {Q : H → B → ℝ}

theorem Markov.column_pairing (h : Markov T J Q) (hp : ∀ a b, 0 ≤ T a b)
    (hc : ∀ b, col T b = col Q b) (f : A → ℝ) (b : B) :
    (∑ a, T a b * f a) =
      col T b * ∑ a, ∑ i, J a i * f a * density Q i b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := h.through hp hc b a
  rw [show (∑ i, J a i * f a * density Q i b) = row T a * density T a b * f a from
      by rw [he, Finset.sum_mul]
         exact Finset.sum_congr rfl fun i _ => by ring,
    row_mul_density hp]
  by_cases hb : col T b = 0
  · have hle : T a b ≤ col T b :=
      Finset.single_le_sum (f := fun i => T i b) (fun i _ => hp i b) (Finset.mem_univ a)
    rw [hb, zero_mul, le_antisymm (hle.trans hb.le) (hp a b), zero_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ hb]

theorem Markov.exterior_bound (h : Markov T J Q)
    (hp : ∀ a b, 0 ≤ T a b) (hq : ∀ i b, 0 ≤ Q i b)
    (h1 : (∑ i, ∑ b, Q i b) = 1) (hc : ∀ b, col T b = col Q b)
    {C ε : ℝ} (hC : 0 < C) (ht : CrossRatioBound Q C)
    (f : B → A → ℝ)
    (hpair : ∀ b, ∀ g : H → ℝ, (∀ i, |g i| ≤ 1) →
      |∑ a, ∑ i, J a i * f b a * g i| ≤ ε) :
    |∑ a, ∑ b, T a b * f b a| ≤ C * ε := by
  have hs : (∑ b, col T b) = 1 := by
    simp_rw [hc, col]
    rw [Finset.sum_comm, h1]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b, col T b * (C * ε) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [h.column_pairing hp hc, abs_mul, abs_of_nonneg (col_nonneg hp _)]
      refine mul_le_mul_of_nonneg_left ?_ (col_nonneg hp b)
      have hb := hpair b (fun i => density Q i b / C) fun i => by
        rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
        exact density_abs_le hq h1 hC.le ht i b
      simp only [← mul_div_assoc, ← Finset.sum_div, abs_div, abs_of_pos hC,
        div_le_iff₀ hC] at hb
      exact hb.trans_eq (mul_comm _ _)
    _ = C * ε := by rw [← Finset.sum_mul, hs, one_mul]

variable {ι : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {U V W : Finset ι}

theorem Separates.exterior_bound (h : Separates ν U V W)
    {C ε : ℝ} (hC : 0 < C) (ht : CrossRatioBound (pair ν V W) C)
    (f : Pattern W → Pattern U → ℝ)
    (hpair : ∀ b, ∀ g : Pattern V → ℝ, (∀ i, |g i| ≤ 1) →
      |∑ a, ∑ i, pair ν U V a i * f b a * g i| ≤ ε) :
    |∑ a, ∑ b, pair ν U W a b * f b a| ≤ C * ε :=
  h.markov.exterior_bound (pair_nonneg ν) (pair_nonneg ν) (sum_pair ν V W)
    (fun b => by rw [col_pair, col_pair]) hC ht f hpair

end UniqueCFT.Entropy.Transfer
end
