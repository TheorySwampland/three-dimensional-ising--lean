module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Two-sided susceptibility scale selection

A record for the squared susceptibility divided by the radius controls
smaller radii. Selecting that record before an approximate maximum of the
quadratic normalization also controls every larger radius.
-/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Filter Set

/-- A scale at which the past susceptibility has a square-root bound and
the future susceptibility has a quadratic bound. -/
structure IsBalancedSusceptibilityScale (χ : ℕ → ℝ) (N : ℕ) : Prop where
  two_le : 2 ≤ N
  past : ∀ r : ℕ, 0 < r → r ≤ N → χ r / χ N ≤ Real.sqrt ((r : ℝ) / (N : ℝ))
  future : ∀ r : ℕ, N ≤ r → χ r / (r : ℝ) ^ 2 ≤ 2 * (χ N / (N : ℝ) ^ 2)

namespace IsBalancedSusceptibilityScale

/-- The past bound puts a fixed fraction of the mass outside the half-radius. -/
theorem half_ratio {χ : ℕ → ℝ} {N : ℕ} (h : IsBalancedSusceptibilityScale χ N) :
    χ (N / 2) / χ N ≤ 3 / 4 := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := h.two_le; omega)
  have hhalf : ((N / 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    apply (div_le_div_iff₀ hN (by norm_num : 0 < (2 : ℝ))).2
    rw [one_mul]
    exact_mod_cast (show (N / 2) * 2 ≤ N by omega)
  refine (h.past (N / 2) (by have := h.two_le; omega) (Nat.div_le_self N 2)).trans ?_
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hhalf.trans (by norm_num)⟩

/-- Express the future bound as a ratio in the units of the selected scale. -/
theorem future_ratio {χ : ℕ → ℝ} {N r : ℕ} (h : IsBalancedSusceptibilityScale χ N)
    (hχN : 0 < χ N) (hr : N ≤ r) : χ r / χ N ≤ 2 * ((r : ℝ) / (N : ℝ)) ^ 2 := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := h.two_le; omega)
  have hrpos : 0 < (r : ℝ) := hN.trans_le (Nat.cast_le.mpr hr)
  have hf := h.future r hr
  rw [← mul_div_assoc] at hf
  have hcross := (div_le_div_iff₀ (sq_pos_of_pos hrpos) (sq_pos_of_pos hN)).1 hf
  rw [div_pow, ← mul_div_assoc]
  exact (div_le_div_iff₀ hχN (sq_pos_of_pos hN)).2 (hcross.trans_eq (by ring))

end IsBalancedSusceptibilityScale

private theorem exists_prefix_record_gt (f : ℕ → ℝ)
    (hunbounded : ∀ B : ℝ, ∃ n : ℕ, B < f n) (b : ℕ) :
    ∃ n > b, ∀ r ≤ n, f r ≤ f n := by
  obtain ⟨m, _, hm⟩ := (Finset.range (b + 1)).exists_max_image f
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ b)⟩
  obtain ⟨a, ha⟩ := hunbounded (f m)
  obtain ⟨n, hn, hmax⟩ := (Finset.range (a + 1)).exists_max_image f
    ⟨a, Finset.mem_range.mpr (Nat.lt_succ_self a)⟩
  have hn_gt : b < n := by
    by_contra! hb
    exact (not_lt_of_ge (hm n (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))))
      (ha.trans_le (hmax a (Finset.mem_range.mpr (Nat.lt_succ_self a))))
  refine ⟨n, hn_gt, fun r hr => hmax r (Finset.mem_range.mpr ?_)⟩
  exact hr.trans_lt (Finset.mem_range.mp hn)

private theorem squared_normalization_unbounded (χ : ℕ → ℝ)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → c * (n : ℝ) ≤ χ n)
    (B : ℝ) : ∃ n : ℕ, B < χ n ^ 2 / (n : ℝ) := by
  obtain ⟨c, hc, n₀, hlower⟩ := hlower
  obtain ⟨a, ha⟩ := exists_nat_gt (B / c ^ 2)
  let n := max n₀ (a + 1)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_lt_succ a).trans_le (le_max_right _ _))
  have ha' : B / c ^ 2 < (n : ℝ) := ha.trans_le (Nat.cast_le.mpr (by dsimp [n]; omega))
  have hB := (div_lt_iff₀ (sq_pos_of_pos hc)).1 ha'
  refine ⟨n, (hB.trans_eq (mul_comm _ _)).trans_le ?_⟩
  apply (le_div_iff₀ hn).2
  calc
    _ = (c * (n : ℝ)) ^ 2 := by ring
    _ ≤ χ n ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le hn.le) (hlower n (le_max_left _ _)) 2

private theorem quadratic_normalization_le_of_squared_record {χ : ℕ → ℝ}
    {N s : ℕ} (hN : 0 < N) (hNs : N ≤ s) (hχN : 0 ≤ χ N) (hχs : 0 ≤ χ s)
    (hrec : χ s ^ 2 / (s : ℝ) ≤ χ N ^ 2 / (N : ℝ)) :
    χ s / (s : ℝ) ^ 2 ≤ χ N / (N : ℝ) ^ 2 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hns : (N : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hNs
  have hs : 0 < (s : ℝ) := hn.trans_le hns
  have hsq (r : ℕ) : (χ r / (r : ℝ) ^ 2) ^ 2 = (χ r ^ 2 / (r : ℝ)) / (r : ℝ) ^ 3 := by
    rw [div_pow, div_div]
    congr 1
    ring
  apply (sq_le_sq₀ (div_nonneg hχs (sq_nonneg _)) (div_nonneg hχN (sq_nonneg _))).1
  rw [hsq, hsq]
  calc
    _ ≤ (χ N ^ 2 / (N : ℝ)) / (s : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hrec (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hn.le hns 3)

private theorem past_ratio_of_squared_record {χ : ℕ → ℝ} {N r : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hχN : 0 < χ N) (hχr : 0 ≤ χ r)
    (hrec : χ r ^ 2 / (r : ℝ) ≤ χ N ^ 2 / (N : ℝ)) :
    χ r / χ N ≤ Real.sqrt ((r : ℝ) / (N : ℝ)) := by
  have hnpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  apply (Real.le_sqrt (div_nonneg hχr hχN.le) (div_nonneg hrpos.le hnpos.le)).2
  rw [div_pow]
  exact (div_le_div_iff₀ (sq_pos_of_pos hχN) hnpos).2
    (((div_le_div_iff₀ hrpos hnpos).1 hrec).trans_eq (mul_comm _ _))

/-- Every threshold is exceeded by a balanced scale under a positive linear
lower bound at large radii and a global quadratic upper bound. -/
theorem exists_balanced_susceptibility_scale_gt (χ : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < χ n)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → c * (n : ℝ) ≤ χ n)
    (hupper : ∃ C : ℝ, ∀ n : ℕ, 0 < n → χ n ≤ C * (n : ℝ) ^ 2)
    (b : ℕ) : ∃ N > b, IsBalancedSusceptibilityScale χ N := by
  let f (n : ℕ) := χ n ^ 2 / (n : ℝ)
  let g (n : ℕ) := χ n / (n : ℝ) ^ 2
  obtain ⟨M, hM, hMrec⟩ := exists_prefix_record_gt f (squared_normalization_unbounded χ hlower)
    (max b 1)
  have hMpos : 0 < M := (Nat.zero_lt_succ 0).trans_le ((le_max_right b 1).trans hM.le)
  let T := g '' Ici M
  obtain ⟨C, hC⟩ := hupper
  have hT : BddAbove T := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hnpos : 0 < n := hMpos.trans_le hn
    exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hnpos))).2 (hC n hnpos)
  have hTM : g M ∈ T := ⟨M, mem_Ici.mpr le_rfl, rfl⟩
  have hsup : 0 < sSup T :=
    (div_pos (hpos M hMpos) (sq_pos_of_pos (Nat.cast_pos.mpr hMpos))).trans_le (le_csSup hT hTM)
  obtain ⟨_, ⟨s, hs, rfl⟩, hnear⟩ :=
    exists_lt_of_lt_csSup (nonempty_of_mem hTM) (half_lt_self hsup)
  obtain ⟨N, hN, hmax⟩ := (Finset.Icc M s).exists_max_image f (Finset.nonempty_Icc.mpr hs)
  have hNM : M ≤ N := (Finset.mem_Icc.mp hN).1
  have hNs : N ≤ s := (Finset.mem_Icc.mp hN).2
  have hNpos := hMpos.trans_le hNM
  have hNrec (r : ℕ) (hr : r ≤ N) : f r ≤ f N := by
    rcases le_or_gt r M with hrM | hrM
    · exact (hMrec r hrM).trans (hmax M (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩))
    · exact hmax r (Finset.mem_Icc.mpr ⟨hrM.le, hr.trans hNs⟩)
  have hg : g s ≤ g N :=
    quadratic_normalization_le_of_squared_record hNpos hNs (hpos N hNpos).le
      (hpos s (hNpos.trans_le hNs)).le (hmax s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩))
  refine ⟨N, ((le_max_left b 1).trans_lt hM).trans_le hNM,
    ⟨by omega, fun r hr hle => past_ratio_of_squared_record hNpos hr (hpos N hNpos)
      (hpos r hr).le (hNrec r hle), fun r hr => ?_⟩⟩
  have hle : g r ≤ sSup T := le_csSup hT ⟨r, mem_Ici.mpr (hNM.trans hr), rfl⟩
  exact hle.trans (show sSup T ≤ 2 * g N by linarith)

/-- There is a strictly increasing cofinal sequence of balanced scales. -/
theorem exists_balanced_susceptibility_scale (χ : ℕ → ℝ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < χ n)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → c * (n : ℝ) ≤ χ n)
    (hupper : ∃ C : ℝ, ∀ n : ℕ, 0 < n → χ n ≤ C * (n : ℝ) ^ 2) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto N atTop atTop ∧
      ∀ j, IsBalancedSusceptibilityScale χ (N j) := by
  obtain ⟨N, hN, hb⟩ := Nat.exists_strictMono_subsequence
    (exists_balanced_susceptibility_scale_gt χ hpos hlower hupper)
  exact ⟨N, hN, hN.tendsto_atTop, hb⟩

/-- Taking any subsequence preserves both scale bounds and cofinality. -/
theorem balancedSusceptibilityScale_subsequence {χ : ℕ → ℝ} {N k : ℕ → ℕ}
    (hN : StrictMono N) (hbalanced : ∀ j, IsBalancedSusceptibilityScale χ (N j))
    (hk : StrictMono k) : StrictMono (N ∘ k) ∧ Tendsto (N ∘ k) atTop atTop ∧
      ∀ j, IsBalancedSusceptibilityScale χ ((N ∘ k) j) :=
  ⟨hN.comp hk, (hN.comp hk).tendsto_atTop, fun j => hbalanced (k j)⟩

end NonzeroQFT
