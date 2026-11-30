module

public import NonzeroQFT.InsertionSeries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The off-diagonal covariance row sum for the point insertion chain in (A33). -/

@[expose] public section
namespace NonzeroQFT

private theorem insertion_row_sum_le_twice_distances {M : ℕ} (i : Fin M)
    (f : ℝ → ℝ) (hf : ∀ k : ℕ, 0 ≤ f ((k + 1 : ℕ) : ℝ)) :
    (∑ j ∈ Finset.univ.erase i, f |(j.val : ℝ) - (i.val : ℝ)|) ≤
      2 * ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) := by
  let s := Finset.univ.erase i
  let left := s.filter fun j => j.val < i.val
  let right := s.filter fun j => ¬ j.val < i.val
  have hleft {j : Fin M} (hj : j ∈ left) : j.val < i.val :=
    (Finset.mem_filter.mp hj).2
  have hright {j : Fin M} (hj : j ∈ right) : i.val < j.val := by
    have hnlt := (Finset.mem_filter.mp hj).2
    have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
      (Fin.ext h)
    omega
  have hsum_left :
      (∑ j ∈ left, f |(j.val : ℝ) - (i.val : ℝ)|) ≤
        ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum_of_injOn (fun j => i.val - j.val - 1) ?_ ?_ ?_ ?_
    · intro j hj k hk heq
      change j ∈ left at hj
      change k ∈ left at hk
      apply Fin.ext
      have hjlt := hleft hj
      have hklt := hleft hk
      dsimp at heq
      omega
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by omega : i.val - j.val - 1 < M)
    · intro j hj
      have hjlt := hleft hj
      have hdist : i.val - j.val - 1 + 1 = i.val - j.val := by omega
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hjlt.le)), neg_sub,
        hdist, Nat.cast_sub hjlt.le]
    · exact fun k _ _ => hf k
  have hsum_right :
      (∑ j ∈ right, f |(j.val : ℝ) - (i.val : ℝ)|) ≤
        ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum_of_injOn (fun j => j.val - i.val - 1) ?_ ?_ ?_ ?_
    · intro j hj k hk heq
      change j ∈ right at hj
      change k ∈ right at hk
      apply Fin.ext
      have hjlt := hright hj
      have hklt := hright hk
      dsimp at heq
      omega
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by omega : j.val - i.val - 1 < M)
    · intro j hj
      have hjlt := hright hj
      have hdist : j.val - i.val - 1 + 1 = j.val - i.val := by omega
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hjlt.le)),
        hdist, Nat.cast_sub hjlt.le]
    · exact fun k _ _ => hf k
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j.val < i.val)]
  exact (add_le_add hsum_left hsum_right).trans_eq (two_mul _).symm

/-- Each positive integer offset occurs at most twice. Separating the powers
of the grid spacing yields a cubic series and a harmonic sum. -/
theorem insertion_row_sum_le_series {M : ℕ} (w : Fin M → Fin M → ℝ) (i : Fin M)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (h : ∀ j : Fin M, j ≠ i → w i j ≤
      A * ((t * |(j.val : ℝ) - (i.val : ℝ)|)⁻¹ ^ 3 +
        (t * |(j.val : ℝ) - (i.val : ℝ)|)⁻¹)) :
    (∑ j ∈ Finset.univ.erase i, w i j) ≤
      2 * A * (t⁻¹ ^ 3 * (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 3) +
        t⁻¹ * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ)⁻¹) := by
  let f (r : ℝ) := (t * r)⁻¹ ^ 3 + (t * r)⁻¹
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, A * f |(j.val : ℝ) - (i.val : ℝ)| :=
      Finset.sum_le_sum fun j hj => h j (Finset.mem_erase.mp hj).1
    _ = A * ∑ j ∈ Finset.univ.erase i, f |(j.val : ℝ) - (i.val : ℝ)| := by
      rw [Finset.mul_sum]
    _ ≤ A * (2 * ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (insertion_row_sum_le_twice_distances i f (by
        intro k
        dsimp [f]
        positivity)) hA
    _ = _ := by
      simp only [f, mul_inv_rev, mul_pow, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      ring

/-- The cubic part of the insertion row sum is bounded uniformly in the
chain length. The harmonic part costs at most a logarithm. -/
theorem insertion_row_sum_le {M : ℕ} (w : Fin M → Fin M → ℝ) (i : Fin M)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (h : ∀ j : Fin M, j ≠ i → w i j ≤
      A * ((t * |(j.val : ℝ) - (i.val : ℝ)|)⁻¹ ^ 3 +
        (t * |(j.val : ℝ) - (i.val : ℝ)|)⁻¹)) :
    (∑ j ∈ Finset.univ.erase i, w i j) ≤
      4 * A * (t⁻¹ ^ 3 + t⁻¹ * Real.log (Real.exp 1 + M)) := by
  calc
    _ ≤ 2 * A * (t⁻¹ ^ 3 * (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 3) +
        t⁻¹ * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ)⁻¹) :=
      insertion_row_sum_le_series w i hA ht h
    _ ≤ 2 * A * (t⁻¹ ^ 3 * 2 + t⁻¹ * (2 * Real.log (Real.exp 1 + M))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (insertion_cubic_sum_le M) (by positivity)
      · exact mul_le_mul_of_nonneg_left (insertion_harmonic_sum_le M) (by positivity)
    _ = _ := by ring

/-- For the reflected chain, the row sum plus one is bounded by a logarithm
of the number of insertions. The prefactor is controlled uniformly in the
chain length by a constant times one plus the inverse cubed spacing. -/
theorem insertion_row_sum_add_one_le {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t) :
    ∃ B : ℝ, 1 ≤ B ∧ B ≤ (1 + 12 * A) * (1 + t⁻¹ ^ 3) ∧
      ∀ (N : ℕ) (w : Fin (2 * N) → Fin (2 * N) → ℝ) (i : Fin (2 * N)),
        (∀ j, j ≠ i → w i j ≤ A * ((t * |(j.val : ℝ) - (i.val : ℝ)|)⁻¹ ^ 3 +
          (t * |(j.val : ℝ) - (i.val : ℝ)|)⁻¹)) →
        1 + (∑ j ∈ Finset.univ.erase i, w i j) ≤ B * Real.log (Real.exp 1 + N) := by
  have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  refine ⟨1 + 12 * A * (1 + t⁻¹ ^ 3), le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · calc
      _ ≤ (1 + t⁻¹ ^ 3) + 12 * A * (1 + t⁻¹ ^ 3) :=
        add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
      _ = _ := by ring
  intro N w i h
  let L := Real.log (Real.exp 1 + N)
  have hL : 1 ≤ L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (Nat.cast_nonneg N))
  have hL₂ : Real.log (Real.exp 1 + ((2 * N : ℕ) : ℝ)) ≤ 2 * L := by
    have hexp : 2 ≤ Real.exp 1 := by
      rw [← one_add_one_eq_two]
      exact Real.add_one_le_exp (1 : ℝ)
    calc
      _ ≤ Real.log ((Real.exp 1 + (N : ℝ)) * (Real.exp 1 + (N : ℝ))) := by
        apply Real.log_le_log (by positivity)
        calc
          _ ≤ 2 * (Real.exp 1 + (N : ℝ)) := by
            push_cast
            linarith [Real.exp_nonneg 1]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hexp.trans
            (le_add_of_nonneg_right (Nat.cast_nonneg N))) (by positivity)
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity)]
        unfold L
        ring
  have hinv : t⁻¹ ≤ 1 + t⁻¹ ^ 3 := by
    by_cases hsmall : t⁻¹ ≤ 1
    · exact hsmall.trans (le_add_of_nonneg_right (by positivity))
    · have hbig : 1 ≤ t⁻¹ := le_of_not_ge hsmall
      calc
        _ = t⁻¹ * 1 := (mul_one _).symm
        _ ≤ t⁻¹ * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hbig) htinv
        _ = t⁻¹ ^ 3 := by ring
        _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have hd : t⁻¹ ^ 3 + t⁻¹ * Real.log (Real.exp 1 + ((2 * N : ℕ) : ℝ)) ≤
      3 * (1 + t⁻¹ ^ 3) * L := by
    calc
      _ ≤ t⁻¹ ^ 3 * L + 2 * (1 + t⁻¹ ^ 3) * L := by
        apply add_le_add
        · exact le_mul_of_one_le_right (by positivity) hL
        · calc
            _ ≤ t⁻¹ * (2 * L) := mul_le_mul_of_nonneg_left hL₂ htinv
            _ = (2 * L) * t⁻¹ := mul_comm _ _
            _ ≤ (2 * L) * (1 + t⁻¹ ^ 3) :=
              mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) (zero_le_one.trans hL))
            _ = _ := by ring
      _ ≤ (1 + t⁻¹ ^ 3) * L + 2 * (1 + t⁻¹ ^ 3) * L := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hL))
          le_rfl
      _ = _ := by ring
  calc
    _ ≤ 1 + 4 * A * (t⁻¹ ^ 3 + t⁻¹ * Real.log (Real.exp 1 + ((2 * N : ℕ) : ℝ))) :=
      add_le_add_right (insertion_row_sum_le w i hA ht h) 1
    _ ≤ L + 4 * A * (3 * (1 + t⁻¹ ^ 3) * L) :=
      add_le_add hL (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by ring

end NonzeroQFT
