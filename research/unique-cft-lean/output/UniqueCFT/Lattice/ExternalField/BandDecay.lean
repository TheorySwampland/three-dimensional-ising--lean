module

public import UniqueCFT.Lattice.ExternalField.BandInput
public import UniqueCFT.Lattice.ExternalField.BandExponent
public import UniqueCFT.Lattice.ExternalField.MiddleBand
public import UniqueCFT.Lattice.Contact.HitScale
public import UniqueCFT.Lattice.Contact.HitGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Single-band screening with mismatched observation grids

All scale, moment and patch choices are made internally. The same
positive exponent works for every fixed geometry and dose range. The
two arrays may have unrelated lattice spacings and different cells.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open MeasureTheory Observation Observation.Gibbs Overlap

private theorem input_diameter {b s n Q : ℕ} {M ℓ ℓ' : ℝ}
    (hM : 0 < M) (hQ : M * (1 + 2 * (b : ℝ)) ≤ Q) (hn : 1 ≤ n)
    (hℓ : (n : ℝ) ≤ ℓ) (hℓ' : (n : ℝ) ≤ ℓ') (hs : (n : ℝ) * s ≤ ℓ) :
    M * (1 + 2 * ((b * s : ℕ) : ℝ) * (ℓ' / ℓ)) ≤ 2 * ((Q : ℝ) * (ℓ' / n)) := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hl := hn'.trans_le hℓ
  have hu := hn'.trans_le hℓ'
  have h₁ : (s : ℝ) * (ℓ' / ℓ) ≤ ℓ' / n := by
    rw [← mul_div_assoc, div_le_div_iff₀ hl hn']
    linarith only [mul_le_mul_of_nonneg_left hs hu.le]
  have h₂ := (one_le_div hn').mpr hℓ'
  rw [Nat.cast_mul]
  calc
    _ ≤ M * (1 + 2 * (b : ℝ)) * (ℓ' / n) := by
      rw [mul_assoc M]
      apply mul_le_mul_of_nonneg_left _ hM.le
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) b), h₂]
    _ ≤ (Q : ℝ) * (ℓ' / n) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The two model-specific visibility hypotheses are given by
`BandInput.of_coordinates` and `BandInput.of_spatial`. The lower bound
on the model dose is needed only on even sites of the central region. -/
theorem exists_mismatched_band_decay (ν : CriticalState) :
    ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 0 < k →
    ∀ M c A A' : ℝ, 0 < M → 0 < c → 0 < A → 0 < A' →
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
    ∀ (D I : Finset Site) (o : Site) (r R d : ℕ) (ℓ ℓ' : ℝ),
      (n : ℝ) ≤ ℓ → (n : ℝ) ≤ ℓ' → ℓ ≤ d → r + 4 * d ≤ R → R ≤ k * d →
      translate o (box R) ⊆ D →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : ↥D → E) (u : ↥I → E),
      BandInput v u M ℓ ℓ' →
      (∀ i, varianceScale ν ℓ * ‖v i‖ ^ 2 ≤ A) →
      (∀ i, varianceScale ν ℓ' * ‖u i‖ ^ 2 ≤ A') →
      (∀ i ∈ reportSet D o r R d, c ≤ varianceScale ν ℓ * ‖v i‖ ^ 2) →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) ≤ C * ((R : ℝ) / ℓ) ^ (-β) := by
  obtain ⟨p, α, β, B, hp, hβ, hB, he, hratio⟩ := exists_band_exponents ν
  refine ⟨β, hβ, ?_⟩
  intro k hk M c A A' hM hc hA hA'
  obtain ⟨a, b, τ, hb, hba, hτ, hband⟩ := exists_middle_band_power ν k hk le_rfl hp
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max 1 (M * (1 + 2 * (b : ℝ))))
  have hQ₀ : 1 ≤ Q := by exact_mod_cast (le_max_left _ _).trans hQ
  obtain ⟨n, δ, hn, han, hδ, hmodel, hinput⟩ :=
    exists_report_dose_ge ν a hb hp hτ hc hA hA' hQ₀
  obtain ⟨C, hC, hbound⟩ := hband δ B hδ hB.le
  refine ⟨n, C, hn, hC, ?_⟩
  intro D I o r R d ℓ ℓ' hℓ hℓ' hℓd hr hR hD E _ _ _ _ _ v u hx hv hu hl
  have hℓR : ℓ ≤ (R : ℝ) := hℓd.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨s, K, hs, h₁, h₂, hsR, hK, hlow, high, hscale⟩ := exists_report_scale hn hℓ hℓR
  have hd : a * s ≤ d := (Nat.mul_le_mul_right s han).trans (by exact_mod_cast h₁.trans hℓd)
  have hsmall := (Nat.mul_lt_mul_of_pos_right hba hs).trans_le hd
  have hT : 1 ≤ (Q : ℝ) * (ℓ' / n) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hQ₀) ((one_le_div (Nat.cast_pos.mpr hn)).mpr hℓ')
  have hwidth := input_diameter hM ((le_max_right _ _).trans hQ) hn hℓ hℓ' h₁
  have h := hbound D o (arrayFieldLaw v u) r R d s K α hs hd hr hR hlow high hD
    (fun _ ht _ _ hm => hx.patch hp hb hs hsmall ht hm hT hwidth
      (fun i => (hmodel s ℓ _ hs h₁ h₂ (sq_nonneg _)).1 (hv i))
      (fun i => hinput ℓ' _ hℓ' (hu i)))
    (BulkReport.of_arrayFieldLaw u hx.orthogonal
      (fun i hi => (hmodel s ℓ _ hs h₁ h₂ (sq_nonneg _)).2 (hl i hi)))
    (hratio s R K hs hsR hK high)
  rw [he] at h
  have hℓ₀ := (Nat.cast_pos.mpr hn).trans_le hℓ
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (div_pos (hℓ₀.trans_le hℓR) hℓ₀) hscale
      (neg_nonpos.mpr hβ.le)) hC.le)

end UniqueCFT.Mixing
end
