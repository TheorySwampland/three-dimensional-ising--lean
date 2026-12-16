module

public import UniqueCFT.Lattice.ExternalField.Screening
public import UniqueCFT.Lattice.ExternalField.SpatialMask

/-!
# Local dose conditions for spatial screening

Only model sites inside the outer cube and input sites seen from this
cube need the upper dose bounds. No control on the rest of either array
is needed. Visibility may be measured in an ambient real L² space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Gibbs Overlap MeasureTheory
open scoped Classical RealInnerProductSpace

theorem exists_local_band_decay (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {M c A A' N : ℝ} (hM : 0 < M) (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') (hN : 0 ≤ N) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
    ∀ (D U : Finset Site) (o : Site) (r R d : ℕ) (ℓ ℓ' : ℝ),
      (n : ℝ) ≤ ℓ → (n : ℝ) ≤ ℓ' → n ≤ d →
      r + 4 * d ≤ R → R ≤ k * d → translate o (box R) ⊆ D →
    ∀ {X E : Type} [MeasurableSpace X] {μ : Measure X}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      [FiniteDimensional ℝ E] {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} (v : ↥D → E) (u : ↥U → E),
      SpatialCells L v → SpatialCells L u →
      (∀ z : ℝ, 1 ≤ z → SpatialRange L v u z (M * (1 + z * (ℓ' / ℓ)))) →
      (∀ z : ℝ, 1 ≤ z → SpatialRange L u v z (M * (1 + z * (ℓ / ℓ')))) →
      (∀ i : ↥D, latticeRadius (i.val - o) ≤ R → varianceScale ν ℓ * ‖v i‖ ^ 2 ≤ A) →
      (∀ i : ↥D, latticeRadius (i.val - o) ≤ R → ∀ j : ↥U, ⟪v i, u j⟫ ≠ 0 →
        varianceScale ν ℓ' * ‖u j‖ ^ 2 ≤ A') →
      (∀ i ∈ reportSet D o r R d, c ≤ varianceScale ν ℓ * ‖v i‖ ^ 2) →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) ≤ C * ((R : ℝ) / ℓ) ^ (-N) := by
  obtain ⟨n, C, hn, hC, h⟩ := exists_band_decay ν k hk hM hc hA hA' hN
  refine ⟨n, C, hn, hC, ?_⟩
  intro D U o r R d ℓ ℓ' hl hl' hd hr hR hD X E _ μ _ _ _ _ _ L v u hv hu hvis hrev
    hmodel hinput hlow
  let S := inside D o R
  let T := Finset.univ.filter fun j : ↥U => ∃ i ∈ S, ⟪v i, u j⟫ ≠ 0
  have hS (i : ↥D) (_ : r < latticeRadius (i.val - o)) (hi : latticeRadius (i.val - o) < R) :
      i ∈ S := mem_inside.mpr hi.le
  have hT (i : ↥D) (hi : r < latticeRadius (i.val - o)) (hi' : latticeRadius (i.val - o) < R)
      (j : ↥U) (hj : j ∉ T) : ⟪v i, u j⟫ = 0 :=
    by_contra fun he => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hS i hi hi', he⟩)
  rw [integral_bandCost_mask o (by omega : r < R) v u S T hS hT]
  refine h D U o r R d ℓ ℓ' hl hl' hd hr hR hD _ _
    (PairedInput.of_spatial_mask S T hv hu hvis hrev) ?_ ?_ ?_
  · intro i
    by_cases hi : i ∈ S
    · rw [mask, ite_eq_left hi]
      exact hmodel i (mem_inside.mp hi)
    · simpa only [mask, hi, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using hA.le
  · intro j
    by_cases hj : j ∈ T
    · rw [mask, ite_eq_left hj]
      obtain ⟨i, hi, he⟩ := (Finset.mem_filter.mp hj).2
      exact hinput i (mem_inside.mp hi) j he
    · simpa only [mask, hj, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using hA'.le
  · intro i hi
    have hi' : i ∈ S := mem_inside.mpr ((Nat.le_add_right _ _).trans (mem_reportSet.mp hi).2.1)
    rw [mask, ite_eq_left hi']
    exact hlow i hi

end UniqueCFT.Mixing
end
