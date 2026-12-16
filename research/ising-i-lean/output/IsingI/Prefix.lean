module

public import IsingI.Prefix.Iteration

/-! Transfer from marked annuli to the original folded experiment. This uses
the clipping argument of NonGaussianQFT.Annulus.Tail under the shell condition.
A common threshold and exponential rate work for every sufficiently large base,
in particular for a power of two. -/

@[expose] public section
noncomputable section
open IsingI.Prefix

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter

private theorem exp_prefix_le_keep (ν : CriticalState) (d t N n : ℕ)
    (x : Site) (K : Finset Site) (j : ℕ) :
    Real.exp (-(prefixScore ν d t N (n+j) x K)) ≤ (block ν x (window d t N n) j).keep K := by
  induction j with
  | zero =>
    rw [block_keep_zero, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (prefixScore_nonneg _ _ _ _ _ _ _)
  | succ j ih =>
    rw [← Nat.add_assoc, prefixScore_succ, neg_add, Real.exp_add, block_keep_succ]
    exact mul_le_mul ih (exp_neg_score_le_step_keep ν x (window d t N n j) K)
      (Real.exp_pos _).le (Mark.keep_nonneg _ _)

private theorem indicator_le_keep (ν : CriticalState) (d t N k : ℕ)
    (x : Site) (K : Finset Site) (α : ℝ) :
    (if x ∈ K ∧ prefixScore ν d t N k x K < α * (k : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (α * (k : ℝ)) *
      (if x ∈ K then (block ν x (window d t N (k/2)) (k/2)).keep K else 0) := by
  split
  · rename_i h
    rw [ite_eq_left h.1]
    have hs : prefixScore ν d t N (k/2+k/2) x K ≤ prefixScore ν d t N k x K :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => score_nonneg _ _ _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_prefix_le_keep ν d t N (k/2) x K (k/2))
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hs.trans h.2.le)
  · exact mul_nonneg (Real.exp_pos _).le (by split; exact Mark.keep_nonneg _ _; exact le_rfl)

/-- Use the slack between the contraction factor and one to absorb the
small threshold in the exponential Markov inequality. -/
private theorem exists_threshold {ρ : ℝ} (hρ : 1/2 ≤ ρ) (hρ' : ρ < 1) :
    ∃ α q : ℝ, 0 < α ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ,
      Real.exp (α * (k : ℝ)) * ρ^(k/2) ≤ 2 * q^k := by
  let a := Real.sqrt ρ
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hsq : a^2 = ρ := Real.sq_sqrt (by linarith)
  have ha' : a < 1 := by nlinarith
  have ha₂ : 1 ≤ 2*a := by nlinarith
  let α := (1-a)/2
  have hα : 0 < α := by unfold α; linarith
  have hq : Real.exp α * a < 1 := by
    have hh : a < Real.exp (-α) :=
      lt_of_lt_of_le (by unfold α; linarith) (Real.add_one_le_exp (-α))
    calc
      _ < Real.exp α * Real.exp (-α) := mul_lt_mul_of_pos_left hh (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨α, Real.exp α * a, hα, by positivity, hq, fun k => ?_⟩
  have hk : ρ^(k/2) ≤ 2*a^k := by
    rw [← hsq, ← pow_mul]
    calc
      _ ≤ 2 * a * a^(2 * (k/2)) := le_mul_of_one_le_left (pow_nonneg ha.le _) ha₂
      _ = 2 * a^(2 * (k/2) + 1) := by rw [pow_succ', mul_assoc]
      _ ≤ 2 * a^k := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ha.le ha'.le (by omega)) (by norm_num)
  rw [mul_comm α, Real.exp_natCast_mul, mul_pow, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hk (pow_nonneg (Real.exp_pos _).le _)

private theorem attached_window_le (ν : CriticalState) (h : VanishingShell ν) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ ρ C : ℝ, 1/2 ≤ ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ d t N n : ℕ, D ≤ d → 0 < t → 2*n ≤ N →
      ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4*x i →
        ∀ᶠ R in atTop, attached R i (fun A =>
          if x ∈ A then (block ν x (window d t N n) n).keep A else 0) ≤
          C * pin ν i x * ρ^n := by
  obtain ⟨D, hD, ρ, hρ, hρ', hdec⟩ := exists_window_decay_of_shell ν h
  obtain ⟨C, hC, hpin⟩ := exists_attached_block_le_of_shell ν h
  refine ⟨D, hD, ρ, 2+C, hρ, hρ', by positivity, ?_⟩
  intro d t N n hd ht hn i x hx
  have hd' := hD.trans hd
  have hr (l) (hl : l < n) : 0 < window d t N n l ∧ 128 * window d t N n l ≤ rad d t N 0 := by
    obtain ⟨h₀, h₁, _⟩ := window_geometry hd' ht hn hl
    exact ⟨h₀, by omega⟩
  have hpos := pin_pos ν i x
  have hρ₀ : 0 < ρ := by linarith
  have hsum := (window_sum hd' ht hn).trans
    ((div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ d))).trans
      (pow_le_pow_left₀ (by norm_num) hρ n))
  filter_upwards [hpin _ (rad_pos (by omega : 0 < d) ht N 0) i x hx
    (window d t N n) n hr (pin ν i x * ρ^n) (by positivity)] with R hR
  apply hR.trans
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hC.le) hpos.le
  linarith only [hb, hdec d t N n hd ht hn i x hx]


/-- Uniformly over the choice of sufficiently large base, the probability of
a thin prefix is exponentially small relative to the two-point scale. -/
theorem exists_prefix_tail_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ α C ρ : ℝ, 0 < α ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ d : ℕ, D ≤ d → HasPrefixTail ν d α C ρ := by
  obtain ⟨D, hD, ρ, C, hρ, hρ', hC, hblock⟩ := attached_window_le ν h
  obtain ⟨α, q, hα, hq, hq', hcut⟩ := exists_threshold hρ hρ'
  obtain ⟨B, hB, hpin⟩ := exists_pin_le ν
  refine ⟨D, hD, α, 2*C*B, q, hα, by positivity, hq, hq', ?_⟩
  intro d hd t N k ht hk i x hx
  have he := hpin _ (rad_pos (by omega : 0 < d) ht N 0) i x (by omega)
  have hp := pin_pos ν i x
  filter_upwards [hblock d t N (k/2) hd ht (by omega) i x hx] with R hR
  apply (attached_mono (r := R) (i := i) (fun K => indicator_le_keep ν d t N k x K α)).trans
  rw [attached_const_mul]
  calc
    _ ≤ Real.exp (α * (k : ℝ)) * (C * pin ν i x * ρ^(k/2)) :=
      mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
    _ = C * pin ν i x * (Real.exp (α * (k : ℝ)) * ρ^(k/2)) := by ring
    _ ≤ C * pin ν i x * (2 * q^k) :=
      mul_le_mul_of_nonneg_left (hcut k) (by positivity)
    _ ≤ C * (B * (boxSusceptibility ν (rad d t N 0) / (rad d t N 0 : ℝ)^3)) * (2*q^k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) (by positivity)
    _ = _ := by ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

/-- Failure of the uniform bubble estimate gives the clipped prefix bound
with the same constants for all large choices of the geometric base. -/
theorem exists_prefix_tail_from (ν : CriticalState) (h : ¬ UniformBubble ν) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ α C ρ : ℝ, 0 < α ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ d : ℕ, D ≤ d → HasPrefixTail ν d α C ρ :=
  exists_prefix_tail_of_shell ν (vanishingShell ν h)

/-- Choose a dyadic base before specifying the number or location of the annuli. -/
theorem exists_dyadic_prefix_tail (ν : CriticalState) (h : ¬ UniformBubble ν) :
    ∃ e : ℕ, 0 < e ∧ ∃ α C ρ : ℝ,
      0 < α ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ HasPrefixTail ν (2 ^ e) α C ρ := by
  obtain ⟨D, hD, α, C, ρ, hα, hC, hρ, hρ', hb⟩ := exists_prefix_tail_from ν h
  exact ⟨D, by omega, α, C, ρ, hα, hC, hρ, hρ', hb _ Nat.lt_two_pow_self.le⟩

/-- The even-base statement in the original prefix-tail interface. -/
theorem exists_prefix_tail (ν : CriticalState) (h : ¬ UniformBubble ν) :
    ∃ d : ℕ, 2 ≤ d ∧ Even d ∧ ∃ α C ρ : ℝ,
      0 < α ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ HasPrefixTail ν d α C ρ := by
  obtain ⟨e, he, ht⟩ := exists_dyadic_prefix_tail ν h
  exact ⟨2 ^ e, Nat.one_lt_two_pow he.ne', Even.pow_of_ne_zero even_two he.ne', ht⟩

end IsingI
end
