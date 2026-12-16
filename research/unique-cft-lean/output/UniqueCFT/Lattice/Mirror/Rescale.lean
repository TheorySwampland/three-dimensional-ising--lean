module

public import UniqueCFT.Lattice.Mirror.Channel
import IsingI.WireBound.Absorb

/-! The separating shells are fixed multiples of the two radii.
Volume comparison alone absorbs this change of scale in either channel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit

variable {r s t R L : ℕ}

theorem ratio_rescale (ν : CriticalState) (evenSpin : Bool) (hr : 0 < r)
    (hrs : r ≤ s) (hs : s ≤ L * r) (ht : 0 < t) (htR : t ≤ R) (hR : R ≤ L * t) :
    channelRatio ν evenSpin s t ≤ (L : ℝ) ^ 8 * channelRatio ν evenSpin r R := by
  have hs' := hr.trans_le hrs
  have hR' := ht.trans_le htR
  have hL : 1 ≤ L := Nat.pos_of_ne_zero fun he => by simp [he, hs'.ne'] at hs
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ := IsingI.WireBound.root_density_le ν hr hrs hs
  have h₂ := IsingI.WireBound.root_density_le ν ht htR hR
  have h : Real.sqrt (density ν t / density ν s) ≤
      (L : ℝ)^4 * Real.sqrt (density ν R / density ν r) := by
    rw [Real.sqrt_div (density_pos ν ht).le, Real.sqrt_div (density_pos ν hR').le,
      ← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.mpr (density_pos ν hs'))
        (Real.sqrt_pos.mpr (density_pos ν hr))]
    exact (mul_le_mul h₂ h₁ (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  cases evenSpin
  · exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL' (by decide : 4 ≤ 8)) (Real.sqrt_nonneg _))
  · have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (div_nonneg (density_pos ν ht).le (density_pos ν hs').le), mul_pow,
      Real.sq_sqrt (div_nonneg (density_pos ν hR').le (density_pos ν hr).le), ← pow_mul] at he
    exact he

theorem shell_cost_rescale (ν : CriticalState) (evenSpin : Bool) {C : ℝ} (hc : 0 < C)
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ L * r)
    (ht : 0 < t) (htR : t ≤ R) (hR : R ≤ L * t) :
    4 * (C * ((s : ℝ) / t) * channelRatio ν evenSpin s t) ≤
      (4 * C * (L : ℝ)^10) * ((r : ℝ) / R) * channelRatio ν evenSpin r R := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr (ht.trans_le htR)
  have hsL : (s : ℝ) ≤ (L : ℝ) * r := by exact_mod_cast hs
  have hRL : (R : ℝ) ≤ (L : ℝ) * t := by exact_mod_cast hR
  have hst : (s : ℝ) / t ≤ (L : ℝ)^2 * (r / (R : ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht' hR']
    exact (mul_le_mul hsL hRL (by positivity) (by positivity)).trans_eq (by ring)
  have hcost := ratio_rescale ν evenSpin hr hrs hs ht htR hR
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hst hc.le)
    hcost (channelRatio_nonneg ν evenSpin (hr.trans_le hrs) ht) (by positivity))
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  ring

/-- Choose two separating shells using integer radii. The rounding of
the outer one loses at most a factor two. -/
theorem separating_radii {k b : ℕ} (hk : 2 ≤ k) (hb : 1 ≤ b) (hr : 0 < r)
    (hR : b * k * k * r ≤ R) :
    ∃ s t : ℕ, k * r ≤ s ∧ b * s ≤ t ∧ k * t ≤ R ∧ s ≤ (2 * k) * r ∧ R ≤ (2 * k) * t := by
  have hk' : 0 < k := by omega
  have h : b * (k * r) ≤ R / k := by
    rw [Nat.le_div_iff_mul_le hk']
    convert hR using 1
    ring
  have ht : 0 < R / k := (Nat.mul_pos hb (Nat.mul_pos hk' hr)).trans_le h
  refine ⟨k * r, R / k, le_rfl, h, Nat.mul_div_le _ _, ?_, ?_⟩
  · exact Nat.mul_le_mul_right _ (by omega)
  · have he := Nat.div_add_mod R k
    have hf := Nat.mod_lt R hk'
    have hg := Nat.le_mul_of_pos_right k ht
    rw [Nat.mul_assoc]
    omega

end UniqueCFT.Mirror
end
