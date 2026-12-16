module

public import UniqueCFT.Lattice.ExternalField.MiddleBand
public import UniqueCFT.Lattice.Contact.HitGlobal
public import UniqueCFT.Lattice.Contact.HitPatch

/-!
# Single-band screening for actual observation arrays

The matched input needs only orthogonality. For two different grids,
orthogonal coordinate cells may straddle the opposite partition. In
both versions the dose bounds are imposed on the original directions.
The interior and exterior decompositions and the choice of intermediate
surfaces are made in the proof.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit (density)
open Erasure Observation Observation.Gibbs Overlap MeasureTheory

/-- Matched input and model, with any finite-dimensional orthogonal
family of reporting vectors. -/
theorem exists_matched_band_power (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {p : ℝ} (hp : 1 < p) :
    ∃ (a b : ℕ) (τ : ℝ), 1 ≤ b ∧ b < a ∧ 0 < τ ∧
    ∀ δ A : ℝ, 0 < δ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Finset Site) (o : Site) (r R d s K : ℕ) (α : ℝ),
      0 < s → a * s ≤ d → r + 4 * d ≤ R → R ≤ k * d → R ≤ K * s → K * s ≤ 2 * R →
      translate o (box R) ⊆ D → Real.sqrt (density ν R / density ν s) ≤ A * (K : ℝ) ^ (-α) →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : ↥D → E),
      Signal.Orthogonal v →
      (∀ i, 2 * p * ‖v i‖ ^ 2 ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ)) →
      (∀ i ∈ reportSet D o r R d, δ ≤ (s : ℝ) ^ 3 * density ν s * ‖v i‖ ^ 2) →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v v) ≤
        C * (K : ℝ) ^ (1 / 2 - α + 3 * (1 - rate p ^ 4) / 2) := by
  obtain ⟨a, b, τ, hb, hba, hτ, h⟩ := exists_middle_band_power ν k hk le_rfl hp
  refine ⟨a, b, τ, hb, hba, hτ, ?_⟩
  intro δ A hδ hA
  obtain ⟨C, hC, hm⟩ := h δ A hδ hA
  refine ⟨C, hC, ?_⟩
  intro D o r R d s K α hs hd hr hR hK hK' hD hratio E _ _ _ _ _ v hv hu hl
  have hsmall := (Nat.mul_lt_mul_of_pos_right hba hs).trans_le hd
  exact hm D o (arrayFieldLaw v v) r R d s K α hs hd hr hR hK hK' hD
    (fun _ ht _ _ hm => LocalReport.of_matched_patch hp hb hs hsmall ht hm hv hu)
    (BulkReport.of_arrayFieldLaw v hv hl) hratio

/-- Coordinate arrays on potentially different lattices, with a
visibility bound and separate upper dose bounds. The lower dose is
only imposed on the even reporting sites in the model. -/
theorem exists_coordinate_band_power (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {p : ℝ} (hp : 1 < p) :
    ∃ (a b : ℕ) (τ : ℝ), 1 ≤ b ∧ b < a ∧ 0 < τ ∧
    ∀ δ A : ℝ, 0 < δ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Finset Site) (o : Site) (r R d s K : ℕ) (α : ℝ),
      0 < s → a * s ≤ d → r + 4 * d ≤ R → R ≤ k * d → R ≤ K * s → K * s ≤ 2 * R →
      translate o (box R) ⊆ D → Real.sqrt (density ν R / density ν s) ≤ A * (K : ℝ) ^ (-α) →
    ∀ {ι : Type} [Fintype ι] {I : Finset Site}
      (v : ↥D → EuclideanSpace ℝ ι) (u : ↥I → EuclideanSpace ℝ ι) (t : ℝ), 1 ≤ t →
      SeparateCells v → SeparateCells u →
      CellRange v u (2 * ((b * s : ℕ) : ℝ)) (2 * t) →
      (∀ i, 2 * p * ‖v i‖ ^ 2 ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ)) →
      (∀ i, ‖u i‖ ^ 2 ≤ τ / varianceScale ν t) →
      (∀ i ∈ reportSet D o r R d, δ ≤ (s : ℝ) ^ 3 * density ν s * ‖v i‖ ^ 2) →
      (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) ≤
        C * (K : ℝ) ^ (1 / 2 - α + 3 * (1 - rate p ^ 4) / 2) := by
  obtain ⟨a, b, τ, hb, hba, hτ, h⟩ := exists_middle_band_power ν k hk le_rfl hp
  refine ⟨a, b, τ, hb, hba, hτ, ?_⟩
  intro δ A hδ hA
  obtain ⟨C, hC, hm⟩ := h δ A hδ hA
  refine ⟨C, hC, ?_⟩
  intro D o r R d s K α hs hd hr hR hK hK' hD hratio ι _ I v u t ht hv hu hvis hv' hu' hl
  have hsmall := (Nat.mul_lt_mul_of_pos_right hba hs).trans_le hd
  exact hm D o (arrayFieldLaw v u) r R d s K α hs hd hr hR hK hK' hD
    (fun _ he _ _ hx => LocalReport.of_coordinates_patch hp hb hs hsmall he hx
      ht hv hu hvis hv' hu') (BulkReport.of_arrayFieldLaw u hv.orthogonal hl) hratio

end UniqueCFT.Mixing
end
