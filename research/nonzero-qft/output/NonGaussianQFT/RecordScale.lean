module

public import NonzeroQFT.BalancedScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

/-!
# Balanced scales with a stronger susceptibility record

The record of `χ(n)² / n^(3 + δ)` controls short distances. The restriction
`δ < 1` makes this record compatible with the quadratic control at large
distances needed for the construction of the field limit.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT Set

/-- Past records of `f` at which all future values of `g` are controlled.
Take the first index `M` where `f` beats the given prefix. Almost maximize
`g` on that tail, then maximize `f` up to the chosen index. The new maximizer
is still on the tail and the comparison hypothesis can only increase `g`. -/
private theorem exists_record_with_future_bound (f g : ℕ → ℝ)
    (hf : ∀ B : ℝ, ∃ n : ℕ, B < f n)
    (hg : ∀ n : ℕ, 0 < n → 0 < g n)
    (hbound : ∃ C : ℝ, ∀ n : ℕ, 0 < n → g n ≤ C)
    (hcomp : ∀ n s : ℕ, 0 < n → n ≤ s → f s ≤ f n → g s ≤ g n)
    (b : ℕ) : ∃ N > b, (∀ r ≤ N, f r ≤ f N) ∧ ∀ r ≥ N, g r ≤ 2 * g N := by
  obtain ⟨i, _, hi⟩ := (Finset.range b.succ).exists_max_image f
    ⟨b, Finset.mem_range_succ_iff.mpr le_rfl⟩
  let M := Nat.find (hf (f i))
  have hM : f i < f M := Nat.find_spec (hf (f i))
  have hbM : b < M := lt_of_not_ge fun h =>
    hM.not_ge (hi M (Finset.mem_range_succ_iff.mpr h))
  have hMpos : 0 < M := (Nat.zero_le b).trans_lt hbM
  let T := g '' Ici M
  obtain ⟨C, hC⟩ := hbound
  have hT : BddAbove T := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact hC n (hMpos.trans_le hn)
  have hTM : g M ∈ T := ⟨M, mem_Ici.mpr le_rfl, rfl⟩
  have hsup := (hg M hMpos).trans_le (le_csSup hT hTM)
  obtain ⟨_, ⟨s, hs, rfl⟩, hnear⟩ :=
    exists_lt_of_lt_csSup (nonempty_of_mem hTM) (half_lt_self hsup)
  obtain ⟨N, hN, hmax⟩ := (Finset.range s.succ).exists_max_image f
    ⟨s, Finset.mem_range_succ_iff.mpr le_rfl⟩
  have hNs := Finset.mem_range_succ_iff.mp hN
  have hMN : M ≤ N := Nat.find_min' (hf (f i))
    (hM.trans_le (hmax M (Finset.mem_range_succ_iff.mpr hs)))
  have hgs := hcomp N s (hMpos.trans_le hMN) hNs
    (hmax s (Finset.mem_range_succ_iff.mpr le_rfl))
  refine ⟨N, hbM.trans_le hMN, fun r hr =>
    hmax r (Finset.mem_range_succ_iff.mpr (hr.trans hNs)), fun r hr => ?_⟩
  have hle : g r ≤ sSup T := le_csSup hT ⟨r, mem_Ici.mpr (hMN.trans hr), rfl⟩
  exact hle.trans (by linarith)

/-- In the units of the record radius, the squared susceptibility ratio
is bounded by the corresponding power of the radius ratio. -/
theorem susceptibility_ratio_sq_of_record {χ : ℕ → ℝ} {p : ℝ} {N r : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hχN : 0 < χ N)
    (hrec : χ r ^ 2 / (r : ℝ) ^ p ≤ χ N ^ 2 / (N : ℝ) ^ p) :
    (χ r / χ N) ^ 2 ≤ ((r : ℝ) / N) ^ p := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [div_pow, Real.div_rpow hr'.le hn.le]
  have hcross := (div_le_div_iff₀ (Real.rpow_pos_of_pos hr' p)
    (Real.rpow_pos_of_pos hn p)).mp hrec
  exact (div_le_div_iff₀ (sq_pos_of_pos hχN) (Real.rpow_pos_of_pos hn p)).mpr
    (hcross.trans_eq (mul_comm _ _))

private theorem quadratic_normalization_le_of_record {χ : ℕ → ℝ} {p : ℝ} {N s : ℕ}
    (hp : p ≤ 4) (hN : 0 < N) (hNs : N ≤ s) (hχN : 0 < χ N) (hχs : 0 < χ s)
    (hrec : χ s ^ 2 / (s : ℝ) ^ p ≤ χ N ^ 2 / (N : ℝ) ^ p) :
    χ s / (s : ℝ) ^ 2 ≤ χ N / (N : ℝ) ^ 2 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < (s : ℝ) := hn.trans_le (Nat.cast_le.mpr hNs)
  have hratio : χ s / χ N ≤ ((s : ℝ) / N) ^ 2 := by
    apply (sq_le_sq₀ (div_pos hχs hχN).le (sq_nonneg _)).mp
    refine (susceptibility_ratio_sq_of_record hN (hN.trans_le hNs) hχN hrec).trans ?_
    rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hn).mpr (Nat.cast_le.mpr hNs))
      (by norm_num; exact hp)
  rw [div_pow, div_le_div_iff₀ hχN (sq_pos_of_pos hn)] at hratio
  exact (div_le_div_iff₀ (sq_pos_of_pos hs) (sq_pos_of_pos hn)).mpr
    (hratio.trans_eq (mul_comm _ _))

/-- Unbounded growth of the squared susceptibility divided by `n^(3 + δ)`
gives increasing record radii which also satisfy the two scale estimates
used in the construction of a nonzero tangent field. -/
theorem exists_balanced_susceptibility_record (χ : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < χ n)
    (hupper : ∃ C : ℝ, ∀ n : ℕ, 0 < n → χ n ≤ C * (n : ℝ) ^ 2)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hunbounded : ∀ B : ℝ, ∃ n : ℕ, B < χ n ^ 2 / (n : ℝ) ^ (3 + δ)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ j, IsBalancedSusceptibilityScale χ (N j) ∧
      ∀ r : ℕ, 0 < r → r ≤ N j →
        χ r ^ 2 / (r : ℝ) ^ (3 + δ) ≤ χ (N j) ^ 2 / (N j : ℝ) ^ (3 + δ) := by
  let f (n : ℕ) := χ n ^ 2 / (n : ℝ) ^ (3 + δ)
  let g (n : ℕ) := χ n / (n : ℝ) ^ 2
  obtain ⟨C, hC⟩ := hupper
  have hg (n : ℕ) (hn : 0 < n) : 0 < g n :=
    div_pos (hpos n hn) (sq_pos_of_pos (Nat.cast_pos.mpr hn))
  have hbound (n : ℕ) (hn : 0 < n) : g n ≤ C :=
    (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn))).mpr (hC n hn)
  have hcomp (n s : ℕ) (hn : 0 < n) (hns : n ≤ s) (hrec : f s ≤ f n) : g s ≤ g n :=
    quadratic_normalization_le_of_record (p := 3 + δ) (by linarith) hn hns
      (hpos n hn) (hpos s (hn.trans_le hns)) hrec
  apply Nat.exists_strictMono_subsequence (P := fun N => IsBalancedSusceptibilityScale χ N ∧
    ∀ r : ℕ, 0 < r → r ≤ N → f r ≤ f N)
  intro b
  obtain ⟨N, hN, hrec, hfuture⟩ :=
    exists_record_with_future_bound f g hunbounded hg ⟨C, hbound⟩ hcomp (max b 1)
  have hn : 0 < N := by omega
  refine ⟨N, by omega, ⟨by omega, ?_, hfuture⟩, fun r _ hr => hrec r hr⟩
  intro r hr hrN
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  apply (Real.le_sqrt (div_pos (hpos r hr) (hpos N hn)).le (div_pos hr' hn').le).mpr
  refine (susceptibility_ratio_sq_of_record hn hr (hpos N hn) (hrec r hrN)).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_ge (div_pos hr' hn')
    ((div_le_one hn').mpr (Nat.cast_le.mpr hrN)) (show (1 : ℝ) ≤ 3 + δ by linarith)).trans_eq
      (Real.rpow_one _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
