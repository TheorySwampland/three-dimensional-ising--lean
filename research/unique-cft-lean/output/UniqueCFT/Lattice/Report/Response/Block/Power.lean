module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A coarse power summation. Assign unit charge to the first square
root of the shell indices. Every later shell keeps a common power gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

def threshold (b n : ℕ) := b + ⌊Real.sqrt n⌋₊ + 1

def charge (b n : ℕ) (θ : ℝ) (m : ℕ) : ℝ :=
  (if m < threshold b n then 1 else 0) + (n : ℝ)^(-θ)

variable {b m n : ℕ} {θ ζ : ℝ}

theorem charge_nonneg (b n : ℕ) (θ : ℝ) (m : ℕ) : 0 ≤ charge b n θ m := by
  unfold charge
  split <;> positivity

theorem charge_short (hm : m < b) : 1 ≤ charge b n θ m := by
  have hl : m < threshold b n := by unfold threshold; omega
  rw [charge,ite_eq_left hl]
  exact le_add_of_nonneg_right (by positivity)

theorem charge_gain (hn : 0 < n) (hm : 0 < m) (hζ : 0 < ζ) (hθ : θ ≤ ζ) :
    ((1 / (m : ℝ)) ^ ζ)^2 ≤ charge b n θ m := by
  have hp : 0 < (m : ℝ) := by positivity
  rw [one_div,← Real.rpow_neg_eq_inv_rpow,← Real.rpow_mul_natCast hp.le,
    mul_comm (-ζ),Real.rpow_natCast_mul hp.le]
  by_cases h : m < threshold b n
  · rw [charge,ite_eq_left h]
    have hh : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hh) (neg_nonpos.mpr hζ.le)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [charge,ite_eq_right h,zero_add]
    have ht : ⌊Real.sqrt n⌋₊ + 1 ≤ m := by unfold threshold at h; omega
    have h₁ : Real.sqrt n ≤ (m : ℝ) := by
      have h₂ : ((⌊Real.sqrt n⌋₊ + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr ht
      rw [Nat.cast_add,Nat.cast_one] at h₂
      exact (Nat.lt_floor_add_one _).le.trans h₂
    apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ))
      (Real.sqrt_le_iff.mp h₁).2 (neg_nonpos.mpr hζ.le)).trans
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (neg_le_neg hθ)

theorem sqrt_le_power (hn : 0 < n) (hθ : θ ≤ 1/2) :
    Real.sqrt n ≤ (n : ℝ) * (n : ℝ)^(-θ) := by
  rw [Real.sqrt_eq_rpow]
  have h : (n : ℝ) * (n : ℝ)^(-θ) = (n : ℝ)^(1 + -θ) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  rw [h]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith)

theorem sum_charge (b : ℕ) (hn : 0 < n) (hθ : θ ≤ 1/2) :
    ∑ m ∈ Finset.range (n+1), charge b n θ m ≤
      ((b : ℝ)+4) * n * (n : ℝ)^(-θ) := by
  let S := (Finset.range (n+1)).filter fun m => m < threshold b n
  have hl : S ⊆ Finset.range (threshold b n) :=
    fun _ hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  have hcard : (S.card : ℝ) ≤ threshold b n :=
    Nat.cast_le.mpr ((Finset.card_le_card hl).trans_eq (Finset.card_range _))
  have h₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h₂ := Real.one_le_sqrt.mpr h₁
  have ht : (threshold b n : ℝ) ≤ ((b : ℝ)+2) * ((n : ℝ) * (n : ℝ)^(-θ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sqrt_le_power hn hθ)
      (by positivity : (0 : ℝ) ≤ (b : ℝ)+2))
    simp only [threshold,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (Real.sqrt_nonneg (n : ℝ)),h₂,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) b)]
  rw [show (∑ m ∈ Finset.range (n+1), charge b n θ m) =
      (S.card : ℝ) + ((n : ℝ)+1) * (n : ℝ)^(-θ) by
    simp only [charge,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one,mul_one,S]]
  linarith only [hcard,ht,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n : ℝ)^(-θ))]

end UniqueCFT.Report.Response.Block
end
