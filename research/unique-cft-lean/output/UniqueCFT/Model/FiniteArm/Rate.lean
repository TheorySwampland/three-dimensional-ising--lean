module

public import UniqueCFT.Model.FiniteArm.Short
public import UniqueCFT.Selection.FiniteArm.Realization
public import UniqueCFT.Conformal.Modular.Table.Tile.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A common table for the three short cuts and the long cap. The
dyadic instantaneous speed margin serves as guard. The two stationary
shoulders give the required bound on the mean speed margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Entropy Entropy.FiniteArm
open Entropy.Pulse Entropy.Pulse.SharedRows Entropy.PulseWord Entropy.PulseWord.Algebra
open Entropy.Sweep Modular.Table Real Filter

def pulseCosts : Costs where
  K := 393216
  shortScale := 1/2
  longScale := 1
  tailScale := 2
  nonneg := by norm_num
  short_pos := by norm_num
  long_pos := by norm_num
  tail_pos := by norm_num

theorem fraction_eq_pow (m : ℕ) : fraction m = (1/4:ℝ)^m := by
  rw [fraction,one_div,← inv_pow,← pow_mul,mul_comm m,pow_mul]
  norm_num

theorem guard_index :
    ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, 0 < m ∧ Guard (dyadic n) (fraction m) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (guard_small (c := 1) one_pos)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨ε,he⟩ := exists_guard (dyadic_pos n) (dyadic_one n)
  obtain ⟨m,hm⟩ := he.form
  have hε := hN n hn ε he
  refine ⟨m,Nat.pos_of_ne_zero ?_,by rwa [fraction_eq_pow,← hm]⟩
  rintro rfl
  rw [hm,pow_zero] at hε
  exact (lt_irrefl _ hε)

def scaledFees (G : ℝ → ℝ) (s : ℝ) := G (exp s)

variable {G : ℝ → ℝ} {s z : ℝ} {n m : ℕ}

theorem pulse_short (G : ℝ → ℝ) (s : ℝ) (n m : ℕ) :
    pulseCosts.short (scaledFees G) (dyadic n) (fraction m) s =
      3*(131072 * (dyadic n ^ 2/fraction m) * G ((1/2)*(fraction m*dyadic n)*exp s)) := by
  have he := fraction_pos m
  have hl := dyadic_pos n
  rw [Costs.short,shifted,scaledFees,exp_add,exp_log (mul_pos pulseCosts.short_pos (by positivity))]
  unfold pulseCosts
  dsimp only
  ring

theorem pulse_tail (G : ℝ → ℝ) (s : ℝ) (m : ℕ) :
    2*exp s * Pulse.Short.error (exp s) G m =
      16 * (√(fraction m) * capTail (scaledFees G) (2*√(fraction m)) s) := by
  have hs : √(fraction m) = 1/(2:ℝ)^m := Real.sqrt_sq (by positivity)
  have ht : capTail (scaledFees G) (2*√(fraction m)) s =
      ∑' j : ℕ, G ((2*exp s)/2^m*2^j)/2^j := by
    unfold capTail
    apply tsum_congr
    intro j
    rw [shifted,scaledFees,exp_add,hs,exp_log (by positivity),
      show 2^j*(2*(1/2^m))*exp s = 2*exp s/2^m*2^j by ring,div_pow,one_pow]
    ring
  rw [ht,hs,Pulse.Short.error]
  have := exp_pos s
  field_simp

theorem pulse_guard (hG : ∀ x, 0 ≤ G x) (s z : ℝ) (n m : ℕ) :
    2*exp s * (-z + Pulse.Short.error (exp s) G m) ≤
      -(2*exp s*z) + pulseCosts.cap (scaledFees G) (dyadic n) (fraction m) s := by
  have he := fraction_pos m
  have ht : 0 ≤ capTail (scaledFees G) (2*√(fraction m)) s :=
    tsum_nonneg fun _ => mul_nonneg (by positivity) (hG _)
  rw [mul_add,mul_neg,pulse_tail,Costs.cap]
  apply add_le_add_right
  have h₁ : 0 ≤ √(fraction m) * capTail (scaledFees G) (2*√(fraction m)) s :=
    mul_nonneg (by positivity) ht
  have h₂ : 0 ≤ (dyadic n ^ 2/fraction m) * shifted (scaledFees G) (1*fraction m) s :=
    mul_nonneg (by positivity) (hG _)
  unfold pulseCosts
  dsimp only
  linarith only [h₁,h₂]

end UniqueCFT.Selection.FiniteArm
end
