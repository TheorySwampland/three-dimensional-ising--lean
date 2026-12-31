module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
Selection of susceptibility scales by records of the normalized growth.

The critical Ising susceptibility satisfies the unboundedness hypothesis by equation (8) of
[Euclidean tangent field](https://github.com/TheorySwampland/ising-model/blob/36e3c9e22d37d20ee714ba5ce6797b92056a3e5d/research/critical-3d-ising-conformal-limit/work/euclidean-tangent-field.md#L74-L86)
at exponent one.
-/

@[expose] public section
namespace NonzeroQFT

open Filter

/-- If susceptibility grows faster than linearly along some scales, there are arbitrarily
large record scales controlling all smaller positive radii. This is the inner-scale bound of
the susceptibility selector specialized to exponent one. -/
theorem exists_susceptibility_record_scale (χ : ℕ → ℝ)
    (hpos : ∀ n, 0 < χ n)
    (hunbounded : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < χ n / (n : ℝ)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, 2 ≤ N j) ∧ Tendsto N atTop atTop ∧
      ∀ j m, 0 < m → m ≤ N j → χ m / χ (N j) ≤ (m : ℝ) / (N j : ℝ) := by
  classical
  let normalized : ℕ → ℝ := fun n => χ n / (n : ℝ)
  have exists_record (b : ℕ) :
      ∃ n, b < n ∧ ∀ m ≤ n, normalized m ≤ normalized n := by
    obtain ⟨k, hk, hmax⟩ := (Finset.range (b + 1)).exists_max_image normalized
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ b)⟩
    obtain ⟨a, _, ha⟩ := hunbounded (normalized k)
    have hab : b < a := by
      by_contra! h
      exact (not_lt_of_ge (hmax a (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))) ha
    obtain ⟨n, hn, hrecord⟩ := (Finset.range (a + 1)).exists_max_image normalized
      ⟨a, Finset.mem_range.mpr (Nat.lt_succ_self a)⟩
    have hn_gt : b < n := by
      by_contra! h
      exact (not_lt_of_ge (hmax n (Finset.mem_range.mpr (Nat.lt_succ_of_le h))))
        (ha.trans_le (hrecord a (Finset.mem_range.mpr (Nat.lt_succ_self a))))
    exact ⟨n, hn_gt, fun m hm => hrecord m (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hm.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))))⟩
  choose next hnext hrecord using exists_record
  let N : ℕ → ℕ := fun j => (next^[j + 1]) 1
  have hsucc (j : ℕ) : N (j + 1) = next (N j) :=
    Function.iterate_succ_apply' next (j + 1) 1
  have hmono : StrictMono N :=
    strictMono_nat_of_lt_succ fun j => (hsucc j).symm ▸ hnext (N j)
  have hscale (j : ℕ) : 2 ≤ N j :=
    (hnext 1).trans_le (hmono.monotone (Nat.zero_le j))
  refine ⟨N, hmono, hscale, hmono.tendsto_atTop, ?_⟩
  intro j m hm hmn
  have hrec : normalized m ≤ normalized (N j) := by
    cases j with
    | zero => exact hrecord 1 m hmn
    | succ j =>
      rw [hsucc j] at hmn ⊢
      exact hrecord (N j) m hmn
  have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_real : 0 < (N j : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hscale j))
  apply (div_le_div_iff₀ (hpos (N j)) hn_real).2
  exact ((div_le_div_iff₀ hm_real hn_real).1 hrec).trans_eq (mul_comm _ _)

/-- The record bound at all positive inner radii bounds the half-box ratio. -/
theorem half_susceptibility_ratio_of_record (χ : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ m, 0 < m → m ≤ n → χ m / χ n ≤ (m : ℝ) / (n : ℝ)) :
    χ (n / 2) / χ n ≤ 1 / 2 := by
  refine (h (n/2) (by omega) (Nat.div_le_self n 2)).trans ?_
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (div_le_div_iff₀ hpos (by norm_num : 0 < (2 : ℝ))).2
  rw [one_mul]
  exact_mod_cast (show (n / 2) * 2 ≤ n by omega)

/-- At a susceptibility record scale, the inner half-radius contributes at most half
of the susceptibility. -/
theorem exists_susceptibility_scale (χ : ℕ → ℝ)
    (hpos : ∀ n, 0 < χ n)
    (hunbounded : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < χ n / (n : ℝ)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, 2 ≤ N j) ∧ Tendsto N atTop atTop ∧
      ∀ j, χ (N j / 2) / χ (N j) ≤ 1 / 2 := by
  obtain ⟨N, hmono, hscale, htop, hrecord⟩ :=
    exists_susceptibility_record_scale χ hpos hunbounded
  refine ⟨N, hmono, hscale, htop, fun j => ?_⟩
  exact half_susceptibility_ratio_of_record χ (N j) (hscale j) (hrecord j)

end NonzeroQFT
