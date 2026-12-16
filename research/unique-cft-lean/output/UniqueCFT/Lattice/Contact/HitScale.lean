module

public import UniqueCFT.Lattice.Contact.HitDose

/-! Integer rounding for the observation length and the number of
patch widths crossing the outer radius. The inequalities hold even
for a single lattice spacing or a single patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

/-- Use the floor of the subdivided length for the integer patch radius
and the ceiling of the resulting outer-to-patch ratio for the count. -/
theorem exists_report_scale {n R : ℕ} {ℓ : ℝ} (hn : 1 ≤ n)
    (hℓ : (n : ℝ) ≤ ℓ) (hR : ℓ ≤ (R : ℝ)) :
    ∃ s K : ℕ, 0 < s ∧ (n : ℝ) * s ≤ ℓ ∧ ℓ ≤ 2 * (n : ℝ) * s ∧
      s ≤ R ∧ 0 < K ∧ R ≤ K * s ∧ K * s ≤ 2 * R ∧ (R : ℝ) / ℓ ≤ K := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ₀ := hn₀.trans_le hℓ
  have hR₀ := hℓ₀.trans_le hR
  let s := ⌊ℓ / n⌋₊
  have hs : 0 < s := Nat.le_floor (by simpa using (one_le_div hn₀).mpr hℓ)
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s from hs)
  have hsℓ : (n : ℝ) * s ≤ ℓ := (le_div_iff₀' hn₀).mp (Nat.floor_le (by positivity))
  have hℓs : ℓ ≤ 2 * (n : ℝ) * s := by
    have h := (div_lt_iff₀' hn₀).mp (Nat.lt_floor_add_one (ℓ / n))
    change ℓ < (n : ℝ) * ((s : ℝ) + 1) at h
    linarith only [h, mul_le_mul_of_nonneg_left hs₁ hn₀.le]
  have hsl := (le_mul_of_one_le_left hs'.le hn').trans hsℓ
  have hsr := hsl.trans hR
  let K := ⌈(R : ℝ) / s⌉₊
  have hk : (R : ℝ) / s ≤ K := Nat.le_ceil _
  have hk₀ : 0 < K := Nat.cast_pos.mp ((div_pos hR₀ hs').trans_le hk)
  have hl : (R : ℝ) ≤ (K : ℝ) * s := (div_le_iff₀ hs').mp hk
  have hu : (K : ℝ) * s ≤ 2 * (R : ℝ) := by
    have h := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ (R : ℝ) / s by positivity)) hs'
    rw [add_mul, one_mul, div_mul_cancel₀ _ hs'.ne'] at h
    exact h.le.trans (by linarith only [hsr])
  exact ⟨s, K, hs, hsℓ, hℓs, Nat.cast_le.mp hsr, hk₀, by exact_mod_cast hl,
    by exact_mod_cast hu, (div_le_div_of_nonneg_left hR₀.le hs' hsl).trans hk⟩

end UniqueCFT.Mixing
end
