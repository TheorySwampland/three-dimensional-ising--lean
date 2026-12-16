module

public import UniqueCFT.Lattice.Contact.HitScale
public import UniqueCFT.Lattice.ExternalField.BandArray
public import UniqueCFT.Lattice.ExternalField.BandExponent

/-! Single-band screening for a matched observation array. The only
amplitude conditions are upper and lower bounds in units of the original
observation length. All microscopic subdivision choices are internal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open MeasureTheory Observation Observation.Gibbs Overlap

/-- The decay exponent works simultaneously for every aspect ratio and
positive lower and upper dose constants. Only the even sites of the
middle band have to carry the lower dose. -/
theorem exists_matched_band_decay (ν : CriticalState) :
    ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 0 < k → ∀ c A : ℝ, 0 < c → 0 < A →
      ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
      ∀ (D : Finset Site) (o : Site) (r R d : ℕ) (ℓ : ℝ),
      (n : ℝ) ≤ ℓ → ℓ ≤ d → r + 4 * d ≤ R → R ≤ k * d → translate o (box R) ⊆ D →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : ↥D → E),
      Signal.Orthogonal v →
      (∀ i, varianceScale ν ℓ * ‖v i‖^2 ≤ A) →
      (∀ i ∈ reportSet D o r R d, c ≤ varianceScale ν ℓ * ‖v i‖^2) →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v v) ≤ C * ((R : ℝ) / ℓ) ^ (-β) := by
  obtain ⟨p, α, β, B, hp, hβ, hB, he, hratio⟩ := exists_band_exponents ν
  refine ⟨β, hβ, fun k hk c A hc hA => ?_⟩
  obtain ⟨a, b, τ, hb, _, hτ, hband⟩ := exists_matched_band_power ν k hk hp
  obtain ⟨n, δ, hn, ha, hδ, hdose, _⟩ :=
    exists_report_dose_ge ν a hb hp hτ hc hA hA (le_refl (1 : ℕ))
  obtain ⟨C, hC, hbound⟩ := hband δ B hδ hB.le
  refine ⟨n, C, hn, hC, ?_⟩
  intro D o r R d ℓ hℓ hℓd hr hR hD E _ _ _ _ _ v hv hu hl
  have hℓR : ℓ ≤ (R : ℝ) := hℓd.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨s, K, hs, h₁, h₂, hsR, hK, hlow, high, hscale⟩ :=
    exists_report_scale hn hℓ hℓR
  have hd : a * s ≤ d := (Nat.mul_le_mul_right s ha).trans (by exact_mod_cast h₁.trans hℓd)
  have ht := hbound D o r R d s K α hs hd hr hR hlow high hD
    (hratio s R K hs hsR hK high) v hv
    (fun i => (hdose s ℓ _ hs h₁ h₂ (sq_nonneg _)).1 (hu i))
    (fun i hi => (hdose s ℓ _ hs h₁ h₂ (sq_nonneg _)).2 (hl i hi))
  rw [he] at ht
  have hℓ' := (Nat.cast_pos.mpr hn).trans_le hℓ
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (div_pos (hℓ'.trans_le hℓR) hℓ') hscale
      (neg_nonpos.mpr hβ.le)) hC.le)

end UniqueCFT.Mixing
end
