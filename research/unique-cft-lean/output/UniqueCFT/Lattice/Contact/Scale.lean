module

public import IsingI.BoxHit.Definition
import IsingI.Shell.Density
import IsingI.WireBound.Absorb

/-! Choose a separator well outside the source and a cutoff well
outside the separator, with both dilations uniform over all radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI BoxHit

variable {ν : CriticalState} {A C ε : ℝ} {s b d k : ℕ}

theorem exists_dilation (ν : CriticalState) (b : ℕ) (hb : 1 ≤ b)
    (hA : 0 < A) (hε : 0 < ε) :
    ∃ m : ℕ, b ≤ m ∧ ∀ s : ℕ, 0 < s →
      A * Real.sqrt (density ν (m * s)) ≤ ε * Real.sqrt (density ν s) := by
  obtain ⟨D, hD, hratio⟩ := Shell.density_ratio ν
  obtain ⟨m, hm⟩ := exists_nat_ge (max (b : ℝ) (A^2 * D / ε^2))
  have hb' : b ≤ m := Nat.cast_le.mp ((le_max_left _ _).trans hm)
  have hm' : 0 < m := hb.trans hb'
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm'
  have hbound := (div_le_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right _ _).trans hm)
  refine ⟨m, hb', fun s hs => ?_⟩
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have ht := Nat.le_mul_of_pos_left s hm'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (density_pos ν (hs.trans_le ht)).le,
    Real.sq_sqrt (density_pos ν hs).le]
  calc
    _ ≤ A^2 * (D * ((s : ℝ) / (↑(m * s))) * density ν s) :=
      mul_le_mul_of_nonneg_left (hratio s _ hs ht) (sq_nonneg _)
    _ = (A^2 * D / m) * density ν s := by rw [Nat.cast_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hmR).mpr
      (hbound.trans_eq (mul_comm _ _))) (density_pos ν hs).le

theorem exists_small_shell (ν : CriticalState) (b L : ℕ) (hb : 1 ≤ b) (hL : 1 ≤ L)
    (hA : 0 < A) (hC : 0 < C) (hε : 0 < ε) :
    ∃ m k : ℕ, b ≤ m ∧ L ≤ k ∧ ∀ s : ℕ, 0 < s →
      A / Real.sqrt (density ν s) * (27 * density ν (m * s)) +
        2 * (C * Real.sqrt (density ν (k * (m * s)))) ≤
      ε * Real.sqrt (density ν (m * s)) := by
  obtain ⟨m, hm, h₁⟩ := exists_dilation ν b hb
    (show 0 < 27 * A by positivity) (show 0 < ε / 2 by positivity)
  obtain ⟨k, hk, h₂⟩ := exists_dilation ν L hL
    (show 0 < 2 * C by positivity) (show 0 < ε / 2 by positivity)
  refine ⟨m, k, hm, hk, fun s hs => ?_⟩
  have hd : 0 < m * s := Nat.mul_pos (hb.trans hm) hs
  have hg := Real.sqrt_pos.mpr (density_pos ν hs)
  have hu : A / Real.sqrt (density ν s) * (27 * density ν (m * s)) ≤
      ε / 2 * Real.sqrt (density ν (m * s)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    have hh := mul_le_mul_of_nonneg_right (h₁ s hs) (Real.sqrt_nonneg (density ν (m * s)))
    rw [mul_assoc (27 * A), ← sq, Real.sq_sqrt (density_pos ν hd).le] at hh
    linarith only [hh]
  linarith only [hu, h₂ _ hd]

theorem change_leg_scale (hs : 0 < s) (hb : 1 ≤ b) (hε : 0 < ε)
    {X M : ℝ} (hX : 0 ≤ X) (h : ε * Real.sqrt (density ν (b * s)) * X ≤ M) :
    X ≤ ((b : ℝ)^2 / ε) / Real.sqrt (density ν s) * M := by
  have hg := Real.sqrt_pos.mpr (density_pos ν hs)
  rw [div_mul_eq_mul_div, le_div_iff₀ hg, div_mul_eq_mul_div, le_div_iff₀ hε]
  calc
    _ ≤ X * ((b : ℝ)^2 * Real.sqrt (density ν (b * s))) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (WireBound.root_density_le ν hs (Nat.le_mul_of_pos_left s hb) le_rfl) hX) hε.le
    _ = (b : ℝ)^2 * (ε * Real.sqrt (density ν (b * s)) * X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

end UniqueCFT.Contact
end
