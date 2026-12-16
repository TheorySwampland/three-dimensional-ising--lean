module

public import UniqueCFT.Lattice.Sharp.Dose
public import UniqueCFT.Lattice.Contact.HitMatched
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A uniform choice of observation length

The full site reports reduce the expected annular cost to any prescribed
tolerance. Lengths in a factor-two interval are allowed, so rounding and
minor changes of the macroscopic radius do not affect the choice.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter MeasureTheory
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing UniqueCFT.Observation UniqueCFT.Overlap

private theorem exists_reduction {β ε : ℝ} (hβ : 0 < β) (he : 0 < ε)
    (k : ℕ) (L C : ℝ) :
    ∃ K : ℕ, k ≤ K ∧ Real.exp L * (C * (K : ℝ) ^ (-β)) ≤ ε := by
  have h : Tendsto (fun n : ℕ => Real.exp L * (C * (n : ℝ) ^ (-β))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul C
      |>.const_mul (Real.exp L))
  exact ((eventually_ge_atTop k).and (h.eventually (ge_mem_nhds he))).exists

/-- A bound for all volume observations covering the middle band. The
site list may also include sites outside the band. -/
theorem exists_field_screen (ν : CriticalState) (k : ℕ) (hk : 0 < k) {ε : ℝ}
    (he : 0 < ε) :
    ∃ (K : ℕ) (R₀ L : ℝ), 1 ≤ K ∧ 1 ≤ R₀ ∧
      ∀ (o : Site) (r R d : ℕ), R₀ ≤ R → r + 4 * d ≤ R → R ≤ k * d →
      ∀ ℓ : ℝ, (K : ℝ) * ℓ ≤ R → (R : ℝ) ≤ 2 * K * ℓ →
      0 < ℓ ∧ ℓ ≤ R ∧ r < R ∧
      ∀ D : Finset Site, translate o (box R) ⊆ D →
      (∀ g, bandCost D o r R g ≤ L) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → ↥D), Function.Injective a →
        (∀ j ∈ reportSet D o r R d, j ∈ Set.range a) →
        Real.exp L * (∫ g, bandCost D o r R g ∂fieldLaw a (directions ν ℓ)) ≤ ε := by
  obtain ⟨b, L, hb, _, hcost⟩ := exists_bandCost_bound ν k hk
  obtain ⟨β, hβ, hβ'⟩ := exists_matched_band_decay ν
  obtain ⟨n, C, hn, hC, h⟩ := hβ' k hk 1 1 zero_lt_one zero_lt_one
  obtain ⟨K, hkK, hK⟩ := exists_reduction hβ he k L C
  have hK' : 1 ≤ K := hk.trans_le hkK
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr hK'
  let R₀ := max 1 (2 * (K : ℝ) * max (b : ℝ) n)
  refine ⟨K, R₀, L, hK', le_max_left _ _, ?_⟩
  intro o r R d hR hr hkd ℓ hℓ₁ hℓ₂
  have hℓ : max (b : ℝ) n ≤ ℓ := le_of_mul_le_mul_left
    (((le_max_right _ _).trans hR).trans hℓ₂) (by positivity : 0 < 2 * (K : ℝ))
  have hnℓ := (le_max_right _ _).trans hℓ
  have hℓ' : 0 < ℓ := (Nat.cast_pos.mpr hn).trans_le hnℓ
  have hℓd : ℓ ≤ (d : ℝ) := by
    refine le_of_mul_le_mul_left (hℓ₁.trans ?_) hK₀
    exact_mod_cast hkd.trans (Nat.mul_le_mul_right _ hkK)
  have hbd : b ≤ d := by exact_mod_cast (le_max_left _ _).trans (hℓ.trans hℓd)
  have hdr : d ≤ R - r := by omega
  have hrs : r ≤ k * (R - r) := (show r ≤ R by omega).trans
    (hkd.trans (Nat.mul_le_mul_left k hdr))
  refine ⟨hℓ', hℓd.trans (Nat.cast_le.mpr (by omega)), by omega, fun D hD =>
    ⟨hcost D o r R (hbd.trans hdr) hrs, ?_⟩⟩
  intro I _ _ a ha hobs
  rw [fieldLaw_eq_arrayFieldLaw]
  refine le_trans (mul_le_mul_of_nonneg_left
    (h D o r R d ℓ hnℓ hℓd hr hkd hD (siteArray a (directions ν ℓ))
      (siteArray_orthogonal _ _ ha (directions_orthogonal ν ℓ))
      (dose_le ν a ha hℓ') ?_) (Real.exp_pos _).le) ?_
  · intro j hj
    obtain ⟨i, rfl⟩ := hobs j hj
    exact (dose_eq ν a ha hℓ' i).ge
  · exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hK₀ ((le_div_iff₀ hℓ').mpr hℓ₁)
        (neg_nonpos.mpr hβ.le)) hC.le) (Real.exp_pos _).le) hK

end UniqueCFT.Sharp

end
