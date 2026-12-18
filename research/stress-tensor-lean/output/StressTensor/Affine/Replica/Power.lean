module

public import UniqueCFT.Lattice.Observation.SignalGridScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two dyadic cutoffs are chosen on the whole positive real scale.
All exponents depend only on the arm estimate and the prescribed rate of
the block width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open Filter UniqueCFT.Observation
open Signal
open scoped Topology

/-- α determines the last common-shell radius, of order s^(1−α).
The exponent ε pays for both the volume factor M³ and the Laplace
parameter s^(20ε). -/
structure Power (δ ζ γ : ℝ) where
  α : ℝ
  ε : ℝ
  alpha_pos : 0 < α
  alpha_lt : α < δ
  eps_pos : 0 < ε
  delta : 0 < δ
  delta_lt : δ < 1
  gain : 0 < ζ
  gamma : γ < 3/4
  early : 23 * ε ≤ α * (3/2 - 2*γ)
  regular : 23 * ε + 2 * α ≤ 2 * (δ - α) * ζ
  boundary : 23 * ε + 2 * α ≤ δ

variable {δ ζ γ s M x : ℝ} {m n r : ℕ}

theorem power_nonempty (hδ : 0 < δ) (hδ' : δ < 1) (hζ : 0 < ζ) (hγ : γ < 3/4) :
    Nonempty (Power δ ζ γ) := by
  let α := min (δ/4) (δ * ζ / (2 * (1 + ζ)))
  have h₁ : α ≤ δ/4 := min_le_left _ _
  have h₂ := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ζ))).mp
    (show α ≤ δ * ζ / (2 * (1 + ζ)) from min_le_right _ _)
  have hα : 0 < α := by unfold α; positivity
  have hβ : 0 < 3/2 - 2*γ := by linarith only [hγ]
  let ε := min (α * (3/2 - 2*γ)) (min (δ * ζ) (δ/2)) / 23
  have he : 23 * ε ≤ min (α * (3/2 - 2*γ)) (min (δ * ζ) (δ/2)) :=
    le_of_eq (by unfold ε; ring)
  obtain ⟨he₁, he₂, he₃⟩ := (show 23 * ε ≤ α * (3/2 - 2*γ) ∧
      23 * ε ≤ δ * ζ ∧ 23 * ε ≤ δ/2 by simpa only [le_min_iff] using he)
  exact ⟨⟨α, ε, hα, by linarith only [h₁, hδ], by unfold ε; positivity, hδ, hδ', hζ, hγ,
    he₁, by linarith only [he₂, h₂], by linarith only [he₃, h₁]⟩⟩

namespace Power

variable (u : Power δ ζ γ)

/-- The available macroscopic and terminal scales, with explicit rounding losses. -/
structure Window (B : ℕ) (s : ℝ) (m n r : ℕ) : Prop where
  lower : (2 : ℝ)^m ≤ s
  upper : s < (2 : ℝ)^(m+1)
  stop : n ≤ m
  radius : 0 < r
  large : B * r ≤ 2^n
  diameter : ∀ q : ℕ, (q : ℝ) ≤ 2 * s^(-δ) * s → q ≤ r
  width : dyadicWidth (m+1) n ≤ 2 * s^(-u.α)
  inverse : (dyadicWidth (m+1) n)⁻¹ ≤ 2 * s^u.α
  ratio : (r : ℝ) / (2 : ℝ)^n ≤ 4 * s^(u.α - δ)

theorem window (B : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∃ m n r, u.Window B s m n r := by
  have hsmall : Tendsto (fun s : ℝ => B * (4 * s ^ (u.α - δ))) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (((tendsto_rpow_neg_atTop (sub_pos.mpr u.alpha_lt)).const_mul 4).const_mul (B : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall.eventually_le_const zero_lt_one] with s hs hB
  have hs' := zero_lt_one.trans_le hs
  have h0 : 1 ≤ s^(1-u.α) := Real.one_le_rpow hs
    (sub_nonneg.mpr (u.alpha_lt.trans u.delta_lt).le)
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hs (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near h0 (show (1 : ℝ) < 2 by norm_num)
  have hsub : s^(1-u.α) ≤ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le hs (sub_le_self (1 : ℝ) u.alpha_pos.le)
  have hnm : n ≤ m := by
    by_contra! h
    exact (hn.trans hsub).not_gt
      (hm'.trans_le (pow_le_pow_right₀ (by norm_num) h))
  let r := ⌊2 * s^(-δ) * s⌋₊
  have hr' : 1 ≤ 2 * s^(-δ) * s := by
    have h := Real.one_le_rpow hs (sub_nonneg.mpr u.delta_lt.le)
    rw [Real.rpow_sub hs', Real.rpow_one, div_eq_mul_inv] at h
    rw [Real.rpow_neg hs'.le]
    linarith only [h]
  have hr : 0 < r := Nat.floor_pos.mpr hr'
  have hl : (r : ℝ) ≤ 2 * s^(-δ) * s := Nat.floor_le (zero_le_one.trans hr')
  rw [pow_succ] at hn' hm'
  have hratio : (r : ℝ) / (2 : ℝ)^n ≤ 4 * s^(u.α - δ) := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hn'.le (by positivity : 0 ≤ 2 * s^(u.α - δ))
    have he : 2 * s^(u.α-δ) * s^(1-u.α) = 2 * s^(-δ) * s := by
      rw [mul_assoc, ← Real.rpow_add hs', show u.α - δ + (1-u.α) = -δ + 1 by ring,
        Real.rpow_add hs', Real.rpow_one, mul_assoc]
    rw [he] at h
    linarith only [h, hl]
  refine ⟨m, n, r, hm, by rw [pow_succ]; exact hm', hnm, hr, ?_,
    fun q hq => Nat.le_floor hq, ?_, ?_, hratio⟩
  · have h := (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg B)).trans hB
    rw [← mul_div_assoc, div_le_one (by positivity)] at h
    exact_mod_cast h
  · rw [Gibbs.dyadicWidth_eq hnm, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hm'.le (by positivity : 0 ≤ s^(-u.α))
    rw [sub_eq_neg_add, Real.rpow_add hs', Real.rpow_one] at hn
    linarith only [h, hn]
  · rw [Gibbs.dyadicWidth_eq hnm, inv_div, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hn'.le (by positivity : 0 ≤ s^u.α)
    rw [← Real.rpow_add hs', add_sub_cancel, Real.rpow_one] at h
    linarith only [h, hm]

end Power
end StressTensor.Affine.Replica
end
