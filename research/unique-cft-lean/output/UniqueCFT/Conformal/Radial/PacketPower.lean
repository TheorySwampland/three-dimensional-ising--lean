module

public import UniqueCFT.Conformal.Radial.Packet
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar estimates for the packet truncation. For omitted packets,
the volume growth is absorbed by the moment bound on the radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Filter
open scoped Topology

variable {m N : ℕ} {d r : ℝ}

theorem sample_factor (hN : 0 < N) (m : ℕ) (d : ℝ) :
    (packetRadius m/N)^d * (N:ℝ)^3 = (N:ℝ)^(3-d) * (packetRadius m)^d := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [Real.div_rpow (packetRadius_pos m).le hn.le,Real.rpow_sub hn,Real.rpow_ofNat]
  ring

theorem packet_pow (hd : d ≤ 3) (m : ℕ) : (packetRadius m)^d ≤ (packetRadius m)^3 := by
  simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le (packetRadius_one m) hd

theorem sample_power (hN : 0 < N) (hd : 0 ≤ d ∧ d ≤ 3) (m : ℕ) :
    (packetRadius m/N)^d ≤ (packetRadius m)^3 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact (Real.rpow_le_rpow (by have := packetRadius_pos m; positivity)
    (div_le_self (packetRadius_pos m).le hn) hd.1).trans (packet_pow hd.2 m)

theorem packet_cube (m : ℕ) : (packetRadius m)^3 ≤ (packetRadius m)^8 :=
  pow_le_pow_right₀ (packetRadius_one m) (by decide)

theorem omitted_power (hN : 0 < N) (hm : Nat.sqrt N ≤ m) (hd : 0 ≤ d ∧ d ≤ 3) :
    (N:ℝ)^(3-d) * (packetRadius m)^d ≤ (packetRadius m)^8 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := packetRadius_pos m
  have hu : (N:ℝ) ≤ packetRadius m ^ 2 := by
    have hu' : (N:ℝ) < ((m:ℝ)+1)^2 := by
      exact_mod_cast Nat.sqrt_lt'.mp (Nat.lt_succ_of_le hm)
    exact hu'.le.trans (pow_le_pow_left₀ (by positivity)
      (by unfold packetRadius; linarith only [Nat.cast_nonneg (α := ℝ) m]) 2)
  refine le_trans ?_ (show (packetRadius m)^6 ≤ (packetRadius m)^8 from
    pow_le_pow_right₀ (packetRadius_one m) (by decide))
  rcases le_total (packetRadius m) N with h | h
  · rw [← sample_factor hN]
    have hh : (packetRadius m/N)^d ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr h) hd.1
    apply (mul_le_of_le_one_left (by positivity) hh).trans
    exact (pow_le_pow_left₀ (by positivity) hu 3).trans_eq (by ring)
  · have hh : (N:ℝ)^(3-d) ≤ packetRadius m ^ 3 := by
      apply le_trans (Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr hd.2))
      exact packet_pow (by linarith only [hd.1]) _
    exact (mul_le_mul hh (packet_pow hd.2 m) (by positivity) (by positivity)).trans_eq (by ring)

theorem packet_included (m : ℕ) : ∀ᶠ N : ℕ in atTop, m < Nat.sqrt N := by
  filter_upwards [eventually_ge_atTop ((m+1)^2)] with N hN
  exact Nat.le_sqrt'.mpr hN

theorem packet_small (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ m < Nat.sqrt N, packetRadius m / N ≤ r := by
  obtain ⟨k,hk⟩ := exists_nat_gt (10/r)
  filter_upwards [eventually_ge_atTop (k^2),eventually_gt_atTop (0:ℕ)] with N hN hN'
  intro m hm
  have hs : (10:ℝ) / r < Nat.sqrt N :=
    hk.trans_le (by exact_mod_cast Nat.le_sqrt'.mpr hN)
  have h₁ : (m:ℝ)+1 ≤ Nat.sqrt N := by exact_mod_cast hm
  have h₂ : (Nat.sqrt N:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
  calc
    packetRadius m ≤ 10 * (Nat.sqrt N:ℝ) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
    _ ≤ ((Nat.sqrt N:ℝ) * r) * Nat.sqrt N :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).mp hs).le (by positivity)
    _ = r * (Nat.sqrt N:ℝ)^2 := by ring
    _ ≤ r * N := mul_le_mul_of_nonneg_left h₂ hr.le

end UniqueCFT.Radial
end
