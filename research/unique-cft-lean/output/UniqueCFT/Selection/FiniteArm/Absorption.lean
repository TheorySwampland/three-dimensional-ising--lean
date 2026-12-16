module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption of the short-arm slope difference

The estimates on positive dyadic steps compare two secants at a fixed
ratio. Choose the power before specifying the reading under consideration.
Induction then bounds the deficit uniformly, even when the initial slope
is infinite.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Set Filter
open scoped Topology

def dyadic (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity

theorem dyadic_antitone : Antitone dyadic :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem dyadic_one (n : ℕ) : dyadic n ≤ 1 :=
  (dyadic_antitone (Nat.zero_le n)).trans_eq (pow_zero _)

theorem dyadic_tendsto : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dyadic_shift (n j : ℕ) : (2 : ℝ)^j * dyadic (n+j) = dyadic n := by
  unfold dyadic
  rw [pow_add, mul_left_comm, ← mul_pow]
  norm_num

private theorem exists_exponent {β : ℝ} (hβ : 0 < β) (K : ℝ) (j : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ν < β ∧ K * ((2 : ℝ)^j)^ν < 1 + K := by
  have h : Tendsto (fun x : ℝ => K * ((2 : ℝ)^j)^x) (𝓝[>] 0) (𝓝 K) := by
    have h₀ := (Real.continuous_const_rpow (a := (2 : ℝ)^j)).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0)
    simpa only [Real.rpow_zero, mul_one] using h₀.tendsto.const_mul K
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < β ∧ K * ((2 : ℝ)^j)^x < 1 + K := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hβ), h.eventually_lt_const (by linarith : K < 1 + K)]
      with x hx hx' hu
    exact ⟨hx,hx',hu⟩
  exact h₁.exists

/-- Uniform power bound for a signed deficit. Only an upper bound on
the initial block of values is used. -/
theorem dyadic_absorption {K M β : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hβ : 0 < β) (B : ℝ) (N j : ℕ) (hj : 0 < j) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < β ∧ 0 < C ∧
      ∀ u : ℕ → ℝ, (∀ n < N+j, u n ≤ B) →
        (∀ n ≥ N, (1+K) * u (n+j) ≤ K * u n + M * dyadic (n+j) ^ β) →
        ∀ n, u n ≤ C * dyadic n ^ ν := by
  obtain ⟨ν, hν, hνβ, he⟩ := exists_exponent hβ K j
  let a := K * ((2 : ℝ)^j)^ν
  have ha : 0 < 1 + K - a := sub_pos.mpr he
  let C := max 1 (max (B / dyadic (N+j) ^ ν) (M / (1+K-a)))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbase : B ≤ C * dyadic (N+j) ^ ν :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (dyadic_pos _) _)).mp
      ((le_max_left _ _).trans (le_max_right _ _))
  have hbudget : M ≤ C * (1+K-a) :=
    (div_le_iff₀ ha).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ν,C,hν,hνβ,hC,?_⟩
  intro u hu hstep n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n (N+j) with hn | hn
    · exact (hu n hn).trans (hbase.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (dyadic_pos _).le (dyadic_antitone hn.le) hν.le) hC.le))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ n by omega)
    have hm := ih m (by omega)
    have hpow : dyadic m ^ ν = ((2 : ℝ)^j)^ν * dyadic (m+j)^ν := by
      rw [← Real.mul_rpow (by positivity) (dyadic_pos _).le, dyadic_shift]
    have hsmall := Real.rpow_le_rpow_of_exponent_ge (dyadic_pos (m+j))
      (dyadic_one _) hνβ.le
    apply le_of_mul_le_mul_left _ (show 0 < 1+K by positivity)
    refine (hstep m (by omega)).trans ?_
    calc
      _ ≤ K * (C * dyadic m ^ ν) + (C * (1+K-a)) * dyadic (m+j) ^ ν :=
        add_le_add (mul_le_mul_of_nonneg_left hm hK)
          ((mul_le_mul_of_nonneg_left hsmall hM).trans
            (mul_le_mul_of_nonneg_right hbudget (Real.rpow_pos_of_pos (dyadic_pos _) _).le))
      _ = _ := by rw [hpow]; unfold a; ring

/-- The finite-step net-loss inequality, at every sufficiently small
dyadic step. -/
def StepBound (L : ℝ → ℝ) (I A K M β : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, I ≤ L (8 * dyadic n) +
    K * (L (8 * dyadic n) - L (4 * A * dyadic n)) + M * dyadic n ^ β

/-- A uniform lower bound for all positive lengths below one. Neither
the multiplier A nor the observed secant needs a limiting derivative. -/
theorem slope_absorption {K M β : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hβ : 0 < β) (A B : ℝ) (hA : 0 < A) (N : ℕ) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < β ∧ 0 < C ∧
      ∀ (L : ℝ → ℝ) (I : ℝ), I ≤ B → (∀ v, 0 < v → 0 ≤ L v) →
        AntitoneOn L (Ioi 0) → StepBound L I A K M β N →
        ∀ v, 0 < v → v < 1 → I - C * v ^ ν ≤ L v := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  let k := j+1
  have hshift : 4*A ≤ 8 * (2 : ℝ)^k := by
    unfold k
    rw [pow_succ]
    linarith
  obtain ⟨ν,C,hν,hνβ,hC,hu⟩ := dyadic_absorption hK hM hβ B N k (Nat.succ_pos _)
  refine ⟨ν,C,hν,hνβ,hC,?_⟩
  intro L I hI hL hm hs v hv hv'
  have hpos (n : ℕ) := mul_pos (by norm_num : (0 : ℝ) < 8) (dyadic_pos n)
  have hrec (n : ℕ) (hn : N ≤ n) :
      (1+K) * (I - L (8 * dyadic (n+k))) ≤
        K * (I - L (8 * dyadic n)) + M * dyadic (n+k) ^ β := by
    have ht : 4*A*dyadic (n+k) ≤ 8*dyadic n := by
      calc
        _ ≤ 8 * (2 : ℝ)^k * dyadic (n+k) :=
          mul_le_mul_of_nonneg_right hshift (dyadic_pos _).le
        _ = _ := by rw [mul_assoc, dyadic_shift]
    have he := hm (show 0 < 4*A*dyadic (n+k) from
      mul_pos (by positivity) (dyadic_pos _)) (hpos n) ht
    linarith only [hs (n+k) (by omega), mul_le_mul_of_nonneg_left he hK]
  have hb := hu (fun n => I - L (8 * dyadic n))
    (fun n _ => (sub_le_self _ (hL _ (hpos n))).trans hI) hrec
  obtain ⟨n, hl, hh⟩ := exists_nat_pow_near_of_lt_one
    (by positivity : 0 < v / 8) (by linarith) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have hvn : v ≤ 8 * dyadic n := (div_le_iff₀' (by norm_num)).mp hh
  have hnv : dyadic n ≤ v := by
    rw [pow_succ] at hl
    unfold dyadic
    linarith
  have hcv := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (dyadic_pos _).le hnv hν.le) hC.le
  have hmono := hm hv (hpos n) hvn
  linarith only [hb n, hcv, hmono]

end UniqueCFT.Selection.FiniteArm
end
