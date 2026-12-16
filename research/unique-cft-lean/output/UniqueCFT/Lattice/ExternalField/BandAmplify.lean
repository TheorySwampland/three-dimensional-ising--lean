module

public import UniqueCFT.Lattice.ExternalField.BandDecay
public import UniqueCFT.Lattice.ExternalField.MeanChain
public import UniqueCFT.Lattice.Contact.BandSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplifying one-band decay to any prescribed power

Choose the number of separated bands after fixing the desired power.
The exponent from one band was fixed before the aspect ratio and dose
constants. Consequently the same exponent is available on every more
narrowly spaced family used here.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Gibbs Overlap MeasureTheory

private theorem compare_radii {R R' k : ℕ} {ℓ β : ℝ}
    (hR : 0 < R) (hk : 0 < k) (hℓ : 0 < ℓ) (hβ : 0 < β) (h : R ≤ k * R') :
    ((R' : ℝ) / ℓ) ^ (-β) ≤ (k : ℝ) ^ β * ((R : ℝ) / ℓ) ^ (-β) := by
  have h₁ : (R : ℝ) ≤ (k : ℝ) * R' := by exact_mod_cast h
  have h₂ : (R : ℝ) / ℓ / k ≤ (R' : ℝ) / ℓ := by
    rw [div_le_iff₀' (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ hℓ.le
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (neg_nonpos.mpr hβ.le)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (Nat.cast_nonneg k),
    div_inv_eq_mul, mul_comm]

private theorem product_decay {m : ℕ} {I : Finset ℕ} {F : ℕ → ℝ} {B C β N x : ℝ}
    (hi : I.card = m) (hB : 0 < B) (hC : 0 < C) (hx : 1 ≤ x) (hN : N ≤ β * m)
    (hf : ∀ i ∈ I, 0 ≤ F i) (h : ∀ i ∈ I, F i ≤ C * x ^ (-β)) :
    B ^ I.card * ∏ i ∈ I, F i ≤ (B * C) ^ m * x ^ (-N) := by
  have hupper := Finset.prod_le_prod₀ hf h
  rw [Finset.prod_const, hi, mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hx)] at hupper
  rw [hi, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hupper.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (by linarith only [hN])) (pow_nonneg hC.le _))) (pow_nonneg hB.le _)

/-- Arbitrary power decay once the band has room for the prescribed
number of independent reporting regions. No uniform per-signal estimate
is assumed. -/
theorem exists_amplified_band_decay (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {M c A A' : ℝ} (hM : 0 < M) (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') (N : ℝ) :
    ∃ (m n : ℕ) (C : ℝ), 1 ≤ m ∧ 1 ≤ n ∧ 0 < C ∧
    ∀ (D U : Finset Site) (o : Site) (r R d : ℕ) (ℓ ℓ' : ℝ),
      (n : ℝ) ≤ ℓ → (n : ℝ) ≤ ℓ' → 8 * (m : ℝ) * ℓ ≤ d →
      r + 4 * d ≤ R → R ≤ k * d → translate o (box R) ⊆ D →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : ↥D → E) (u : ↥U → E),
      PairedInput v u M ℓ ℓ' →
      (∀ i, varianceScale ν ℓ * ‖v i‖ ^ 2 ≤ A) →
      (∀ i, varianceScale ν ℓ' * ‖u i‖ ^ 2 ≤ A') →
      (∀ i ∈ reportSet D o r R d, c ≤ varianceScale ν ℓ * ‖v i‖ ^ 2) →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) ≤ C * ((R : ℝ) / ℓ) ^ (-N) := by
  obtain ⟨β, hβ, hband⟩ := exists_mismatched_band_decay ν
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (N / β))
  have hm₁ : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmN := (div_le_iff₀' hβ).mp ((le_max_right _ _).trans hm)
  have hmk : 0 < 8 * m * k := by positivity
  obtain ⟨a, B, ha, hB, hmean⟩ := exists_mean_chain_bound ν _ hmk hM
  obtain ⟨b, C, _, hC, hone⟩ := hband _ hmk M c A A' hM hc hA hA'
  refine ⟨m, max a b, (B * (C * (k : ℝ) ^ β)) ^ m, hm₁,
    ha.trans (le_max_left _ _), by positivity, ?_⟩
  intro D U o r R d ℓ ℓ' hl hl' hroom hr hR hD E _ _ _ _ _ v u hpair hv hu hlow
  have hℓ₁ : 1 ≤ ℓ := (Nat.one_le_cast.mpr (ha.trans (le_max_left a b))).trans hl
  have hℓ := zero_lt_one.trans_le hℓ₁
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm₁
  have hlarge : 8 * m ≤ d := by
    have he := (le_mul_of_one_le_right (by positivity : 0 ≤ 8 * (m : ℝ)) hℓ₁).trans hroom
    exact_mod_cast he
  obtain ⟨w, J, f, I, _, hwd, hsize, hcard, hI, hstep, hstart, hend, hwidth, hgap, hbounds⟩ :=
    exists_band_schedule hm₁ hlarge hr hR
  have hw : ℓ ≤ (w : ℝ) := by
    have hu' : (d : ℝ) ≤ 8 * (m : ℝ) * w := by exact_mod_cast hwd
    exact le_of_mul_le_mul_left (hroom.trans hu') (by positivity : 0 < 8 * (m : ℝ))
  have he : I.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hm₁)
  have hinside (i : ℕ) (hi : i ∈ I) : f (i + 1) + d ≤ R :=
    (Nat.add_le_add_right (hbounds i (hI i hi)).2 d).trans hend
  have hf (i : ℕ) (hi : i ∈ I) : f (i + 1) ≤ R :=
    (Nat.le_add_right _ _).trans (hinside i hi)
  have hl₁ : (a : ℝ) ≤ ℓ := (Nat.cast_le.mpr (le_max_left a b)).trans hl
  have hl₂ : (a : ℝ) ≤ ℓ' := (Nat.cast_le.mpr (le_max_left a b)).trans hl'
  have hchain := hmean D U o r R w ℓ ℓ' (by omega) hsize hl₁ hl₂ hw f J I he hI hstep
    (by omega) (by omega) hf hwidth hgap v u hpair
  have hK : ℓ ≤ (R : ℝ) := by
    have h₁ : 1 ≤ 8 * (m : ℝ) := by linarith only [(Nat.one_le_cast.mpr hm₁ : 1 ≤ (m : ℝ))]
    exact (le_mul_of_one_le_left hℓ.le h₁).trans (hroom.trans (Nat.cast_le.mpr (by omega)))
  refine hchain.trans (product_decay hcard hB (by positivity) ((one_le_div hℓ).mpr hK) hmN ?_ ?_)
  · intro i hi
    exact integral_nonneg fun g => bandCost_nonneg _ (hstep i (hI i hi)) g
  · intro i hi
    have h₁ : (b : ℝ) ≤ ℓ := (Nat.cast_le.mpr (le_max_right a b)).trans hl
    have h₂ : (b : ℝ) ≤ ℓ' := (Nat.cast_le.mpr (le_max_right a b)).trans hl'
    have hh := hstart.trans (hbounds i (hI i hi)).1
    have hu' := hinside i hi
    have ht := hone D U o (f i) (f (i + 1)) w ℓ ℓ' h₁ h₂ hw (hwidth i hi).le
      ((hf i hi).trans hsize) ((IsingI.WireBound.cube_mono o (hf i hi)).trans hD)
      v u hpair.toBandInput hv hu
    have hsub : reportSet D o (f i) (f (i + 1)) w ⊆ reportSet D o r R d := by
      intro x hx
      obtain ⟨hx₁, hx₂, hx₃⟩ := mem_reportSet.mp hx
      exact mem_reportSet.mpr ⟨by omega, by omega, hx₃⟩
    have hradius := hR.trans (Nat.mul_le_mul_left k
      (show d ≤ f (i + 1) by have := hstep i (hI i hi); omega))
    rw [mul_assoc C]
    exact (ht fun x hx => hlow x (hsub hx)).trans (mul_le_mul_of_nonneg_left
      (compare_radii (by omega) hk hℓ hβ hradius) hC.le)

end UniqueCFT.Mixing
end
