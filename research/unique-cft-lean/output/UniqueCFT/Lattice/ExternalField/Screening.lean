module

public import UniqueCFT.Lattice.ExternalField.BandAmplify
import Mathlib.Tactic.Positivity

/-!
# Uniform screening at any prescribed order

For large aspect ratios, separated interior bands amplify the strict
single-band gain. For the remaining ratios the fixed-geometry estimate
already suffices. This yields one estimate with no subdivision or
intermediate scale left to choose.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Gibbs Overlap MeasureTheory

/-- Arbitrary real order of decay for the actual mean log cross ratio.
The dose lower bound is restricted to even sites at distance at least
`d` from both surfaces. The incoming and model grids may be different. -/
theorem exists_band_decay (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {M c A A' N : ℝ} (hM : 0 < M) (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') (hN : 0 ≤ N) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
    ∀ (D U : Finset Site) (o : Site) (r R d : ℕ) (ℓ ℓ' : ℝ),
      (n : ℝ) ≤ ℓ → (n : ℝ) ≤ ℓ' → n ≤ d →
      r + 4 * d ≤ R → R ≤ k * d → translate o (box R) ⊆ D →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : ↥D → E) (u : ↥U → E),
      PairedInput v u M ℓ ℓ' →
      (∀ i, varianceScale ν ℓ * ‖v i‖ ^ 2 ≤ A) →
      (∀ i, varianceScale ν ℓ' * ‖u i‖ ^ 2 ≤ A') →
      (∀ i ∈ reportSet D o r R d, c ≤ varianceScale ν ℓ * ‖v i‖ ^ 2) →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) ≤ C * ((R : ℝ) / ℓ) ^ (-N) := by
  obtain ⟨m, a, C, hm, ha, hC, hfast⟩ := exists_amplified_band_decay ν k hk hM hc hA hA' N
  obtain ⟨b, L, hb, hL, hslow⟩ := exists_bandCost_bound ν k hk
  let K := (k : ℝ) * (8 * (m : ℝ))
  refine ⟨max a b, max C (L * K ^ N), ha.trans (le_max_left _ _),
    hC.trans_le (le_max_left _ _), ?_⟩
  intro D U o r R d ℓ ℓ' hl hl' hd hr hR hD E _ _ _ _ _ v u hpair hv hu hlow
  have hla : (a : ℝ) ≤ ℓ := (Nat.cast_le.mpr (le_max_left a b)).trans hl
  have hla' : (a : ℝ) ≤ ℓ' := (Nat.cast_le.mpr (le_max_left a b)).trans hl'
  have hl₀ := (Nat.cast_pos.mpr ha).trans_le hla
  have hR₀ : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx := div_pos hR₀ hl₀
  by_cases hroom : 8 * (m : ℝ) * ℓ ≤ d
  · exact (hfast D U o r R d ℓ ℓ' hla hla' hroom hr hR hD v u hpair hv hu hlow).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _))
  have hd' : d ≤ R - r := by omega
  have hcst := hslow D o r R (by omega) ((show r ≤ R by omega).trans
    (hR.trans (Nat.mul_le_mul_left k hd')))
  have hmean : (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) ≤ L := by
    simpa using integral_mono (integrable_bandCost o (by omega : r < R) (arrayFieldLaw v u))
      (integrable_const L) hcst
  have hsize : (R : ℝ) / ℓ ≤ K := by
    rw [div_le_iff₀ hl₀]
    unfold K
    rw [mul_assoc]
    have he : (R : ℝ) ≤ (k : ℝ) * d := by exact_mod_cast hR
    exact he.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hroom) (Nat.cast_nonneg _))
  have hpow : ((R : ℝ) / ℓ) ^ N ≤ K ^ N := Real.rpow_le_rpow hx.le hsize hN
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  exact (mul_le_mul hmean hpow (Real.rpow_nonneg hx.le _) hL).trans (le_max_right _ _)

end UniqueCFT.Mixing
end
