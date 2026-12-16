module

public import UniqueCFT.Analysis.Rigidity.Profile.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Very high differences can have arbitrarily good decay without
a known relation between order and decay. Further differences preserve
a fixed decay rate, so the pure bounds also control sufficiently long
mixed differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]

def High (f : Grid ι → V) : Prop :=
  ∀ d : ℕ, ∀ i : ι, ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ z, extent z ^ d * ‖diff (List.replicate N i) f z‖ ≤ K

variable {f : Grid ι → V} {d : ℕ}

theorem high_further (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, extent z ^ d * ‖f z‖ ≤ K)
    (l : List ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, extent z ^ d * ‖diff l f z‖ ≤ K := by
  obtain ⟨K,hK,hf⟩ := h
  refine ⟨2^l.length * ((1+(l.length:ℝ))^d*K),by positivity,fun z => ?_⟩
  have hz := pow_pos (extent_pos z) d
  have hc (y : Grid ι) (hy : Block l.length z y) :
      ‖f y‖ ≤ ((1+(l.length:ℝ))^d*K)/extent z^d := by
    apply (le_div_iff₀' hz).mpr
    have he := pow_le_pow_left₀ (extent_pos z).le (show extent z ≤ (1+(l.length:ℝ))*extent y from
      size_near (by rw [dist_comm]; exact hy.distance)) d
    rw [mul_pow] at he
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hf y) (by positivity)))
  rw [← le_div_iff₀' hz,mul_div_assoc]
  exact diff_bound l hc

theorem High.stage (h : High f) (d : ℕ) (i : ι) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℝ, 0 ≤ K ∧
      ∀ z, extent z ^ d * ‖diff (List.replicate n i) f z‖ ≤ K := by
  obtain ⟨N,hN⟩ := h d i
  refine ⟨N,fun n hn => ?_⟩
  have he := high_further hN (List.replicate (n-N) i)
  rwa [← diff_append,← List.replicate_add,Nat.sub_add_cancel hn] at he

theorem High.mixed (h : High f) (d : ℕ) :
    ∃ m : ℕ, ∀ s : List ι, m < s.length →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ z, extent z ^ d * ‖diff s f z‖ ≤ K := by
  choose N hN using h.stage d
  let n := ∑ i, N i
  refine ⟨Fintype.card ι*n,fun s hs => ?_⟩
  obtain ⟨i,k,hk⟩ := repeated hs
  rw [diff_perm hk,diff_append]
  exact high_further (hN i n (Finset.single_le_sum (f := N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) k

end UniqueCFT.Rigidity.Profile
end
