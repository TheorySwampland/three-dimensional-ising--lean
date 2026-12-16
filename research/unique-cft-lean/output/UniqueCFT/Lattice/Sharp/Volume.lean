module

public import UniqueCFT.Lattice.Sharp.Screen
public import UniqueCFT.Lattice.Sharp.Uniform

/-!
# Approximation by a noisy volume separator

Tests on either side of an annulus can be paired by conditioning on
noisy cell sums in its interior. The amplitude and the permitted cell
diameter are chosen before the lattice, the cells and the tests. For
fixed lattice data the estimate holds along every free exhaustion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter MeasureTheory ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing UniqueCFT.Observation

universe w

/-- Uniform approximation of a product of two bounded observables. It
suffices to report all sites in the middle of the annulus, grouped
into cells of the prescribed spatial resolution. -/
theorem exists_volume_separator (ν : CriticalState) (k : ℕ) (hk : 0 < k) {B ε : ℝ}
    (hB : 1 ≤ B) (he : 0 < ε) :
    ∃ (K : ℕ) (δ R₀ : ℝ), 1 ≤ K ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ (o : Site) (r R d : ℕ), R₀ ≤ R → r + 4 * d ≤ R → R ≤ k * d →
      ∀ ℓ : ℝ, (K : ℝ) * ℓ ≤ R → (R : ℝ) ≤ 2 * K * ℓ →
      ∀ {I : Type} [Fintype I] (x : I → Site), Function.Injective x →
        (Fintype.card I : ℝ) ≤ B * (R : ℝ)^3 →
        (∀ j : Site, r + d ≤ latticeRadius (j - o) → latticeRadius (j - o) + d ≤ R →
          j ∈ Set.range x) → ∀ᶠ D : Finset Site in atTop,
        ∀ (a : I → ↥D), (∀ i, (a i).val = x i) →
        ∀ {κ : Type w} [Fintype κ] [DecidableEq κ] (π : I → κ), Function.Surjective π →
        (∀ i j, π j = π i → (latticeRadius (x i - x j) : ℝ) ≤ δ * R) →
        ∀ (A H : Finset ↥D), A ⊆ inside D o r → H ⊆ outside D o R →
        ∀ u v : (↥D → Bool) → ℝ, SpinLocal A u → SpinLocal H v →
        (∀ σ, |u σ| ≤ 1) → (∀ σ, |v σ| ≤ 1) →
        |(∑ σ, Gibbs.gridPrior D σ * u σ * v σ) -
          ∫ y, posteriorProduct (Gibbs.gridPrior D)
            (readout π (amplitude ν ℓ) (Gibbs.spin a)) u v y
              ∂stdGaussian (EuclideanSpace ℝ κ)| ≤ ε := by
  classical
  obtain ⟨K, N, L, hK, hN, hscreen⟩ := exists_field_screen ν k hk (half_pos he)
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨δ, N', hδ, hN', hcell⟩ := exists_cell_estimate.{0,0,w} ν hB
    (show 0 < (2 * (K : ℝ))^3 by positivity) (half_pos he)
  refine ⟨K, δ, max N N', hK, hδ, hN.trans (le_max_left _ _), ?_⟩
  intro o r R d hR hr hkd ℓ hℓ₁ hℓ₂ I _ x hx hn hobs
  obtain ⟨hℓ, hℓR, hrs, h⟩ := hscreen o r R d ((le_max_left _ _).trans hR)
    hr hkd ℓ hℓ₁ hℓ₂
  filter_upwards [hcell R ((le_max_right _ _).trans hR) x hx hn,
    eventually_ge_atTop (translate o (box R))] with D hp hD
  intro a ha κ _ _ π hπ hd A H hA hH u v hu hv hu' hv'
  have hi : Function.Injective a := fun i j e => hx ((ha i).symm.trans
    ((congrArg Subtype.val e).trans (ha j)))
  obtain ⟨hL, hm⟩ := h D hD
  have ho : ∀ j ∈ reportSet D o r R d, j ∈ Set.range a := by
    intro j hj
    obtain ⟨h₁, h₂, _⟩ := mem_reportSet.mp hj
    obtain ⟨i, hi⟩ := hobs j.val h₁ h₂
    exact ⟨i, Subtype.ext ((ha i).trans hi)⟩
  have ht := hp a ha (directions ν ℓ) (directions_orthogonal ν ℓ)
    (amplitude ν ℓ) (norm_directions ν hℓ) (amplitude_pos ν hℓ)
    (amplitude_le ν hℓ hℓR hℓ₂) π hπ hd o r R hrs L hL A H hA hH u v hu hv hu' hv'
  exact ht.trans ((add_le_add (hm a hi ho) le_rfl).trans_eq (add_halves ε))

end UniqueCFT.Sharp

end
