module

public import StressTensor.Mirror.Line
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one aspect ratio before passing from continuum to lattice.
The fixed lower retention threshold is κ/B³. The approximation fits
at power 3 + δ/2 even when its leading coefficient is small. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter
open scoped Topology

def threshold (B κ : ℝ) : ℝ := κ / B^3

def leading (B : ℝ) : ℝ := 64 / B^3

def remainder (B δ : ℝ) : ℝ := (4/B) ^ (3+δ)

structure Admissible (B κ δ : ℝ) : Prop where
  large : 4 ≤ B
  gain : 0 < δ
  positive : 0 < κ
  small : κ < 1/32
  error : 32 * remainder B δ < threshold B κ
  fit : fitRate (leading B) (threshold B κ) (remainder B δ) < blockRate B (3 + δ/2)
  gap : blockRate B (3 + δ/2) < threshold B κ

variable {B κ δ : ℝ}

theorem remainder_nonneg (hb : 0 < B) (δ : ℝ) : 0 ≤ remainder B δ := by
  unfold remainder
  positivity

theorem remainder_double (hB : 1 ≤ B) (hd : 0 ≤ δ) :
    remainder (B*B) δ * B^3 ≤ remainder B δ := by
  have hb := zero_lt_one.trans_le hB
  have hpow : B ^ (3 : ℕ) ≤ B ^ (3 + δ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith)
  rw [remainder, remainder, ← div_div, Real.div_rpow (by positivity) hb.le]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < B ^ (3 + δ))).mpr
    (mul_le_mul_of_nonneg_left hpow (by positivity))

private theorem small_rate (hδ : 0 < δ) (hc : 0 < κ) (C : ℝ) :
    ∀ᶠ B : ℝ in atTop, C * blockRate B (3+δ) < threshold B κ := by
  have ht := (tendsto_rpow_neg_atTop hδ).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hc, eventually_gt_atTop (0:ℝ)] with B h hb
  rw [blockRate, threshold, Real.rpow_add hb, Real.rpow_ofNat, mul_inv, ← mul_assoc,
    mul_right_comm C, ← div_eq_mul_inv]
  rw [Real.rpow_neg hb.le] at h
  exact div_lt_div_of_pos_right h (by positivity)

theorem admissible_eventually (hκ : 0 < κ) (hκ' : κ < 1/32) (hδ : 0 < δ) :
    ∀ᶠ B : ℝ in atTop, Admissible B κ δ := by
  let C : ℝ := 4 ^ (3+δ)
  have he := small_rate hδ hκ (32*C)
  have hhalf : 0 < δ/2 := half_pos hδ
  have hgap := small_rate hhalf hκ 1
  let D := 1 + 128/κ
  have hsmall := (tendsto_rpow_neg_atTop hhalf).const_mul (C*D)
  rw [mul_zero] at hsmall
  filter_upwards [eventually_ge_atTop 4, he, hgap,
    hsmall.eventually_lt_const zero_lt_one] with B hb he hg hs
  have hp : 0 < B := by linarith
  have hr : remainder B δ = C * blockRate B (3+δ) := by
    dsimp only [remainder, C, blockRate]
    rw [Real.div_rpow (by norm_num) hp.le, div_eq_mul_inv]
  rw [mul_assoc, ← hr] at he
  rw [one_mul] at hg
  refine ⟨hb, hδ, hκ, hκ', he, ?_, hg⟩
  have hr₀ := remainder_nonneg hp δ
  have hm : leading B / (threshold B κ - remainder B δ) ≤ 128/κ := by
    rw [div_le_div_iff₀ (by linarith) hκ]
    have hco : leading B * κ = 64 * threshold B κ := by
      unfold leading threshold
      ring
    linarith only [hco, he, hr₀]
  have hr' : blockRate B (3+δ) = (B ^ (δ/2))⁻¹ * blockRate B (3+δ/2) := by
    rw [blockRate, blockRate, show 3+δ = δ/2 + (3+δ/2) by ring,
      Real.rpow_add hp, mul_inv]
  have hd : 1 + leading B / (threshold B κ - remainder B δ) ≤ D :=
    add_le_add_right hm 1
  rw [Real.rpow_neg hp.le] at hs
  refine (mul_le_mul_of_nonneg_left hd hr₀).trans_lt ?_
  rw [hr, hr', show C * ((B ^ (δ/2))⁻¹ * blockRate B (3+δ/2)) * D =
    C * D * (B ^ (δ/2))⁻¹ * blockRate B (3+δ/2) by ring]
  exact mul_lt_of_lt_one_left (blockRate_pos (by linarith) _) hs

end StressTensor.Mirror
end
