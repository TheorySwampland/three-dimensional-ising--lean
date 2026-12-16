module

public import UniqueCFT.Lattice.ExternalField.PairedInput
public import UniqueCFT.Lattice.Contact.BandMask

/-!
# Spatial visibility after masking

Deleting entire cells cannot create a new pair of overlapping supports.
The two directions of spatial visibility therefore pass unchanged to
the restricted observation arrays.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Gibbs MeasureTheory Filter

variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {D U : Finset Site} {v : ↥D → E} {u : ↥U → E}

/-- Retain an arbitrary subset of sites of a spatial cell family. -/
theorem spatialCells_mask (S : Finset ↥D) (hv : SpatialCells L v) :
    SpatialCells L (mask v S) := by
  intro i j hij
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simpa only [mask, hi, hj, ↓reduceIte] using hv i j hij
    · simp only [mask, hj, hi, ↓reduceIte, map_zero]
      exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ he => Or.inr he
  · simp only [mask, hi, ↓reduceIte, map_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ he => Or.inl he

private theorem sharesSupport_of_mask {S : Finset ↥D} {T : Finset ↥U}
    {i : ↥D} {j : ↥U} (h : sharesSupport μ (L (mask v S i)) (L (mask u T j))) :
    sharesSupport μ (L (v i)) (L (u j)) := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ T
    · simpa only [mask, hi, hj, ↓reduceIte] using h
    · refine (h ?_).elim
      simp only [mask, hi, hj, ↓reduceIte, map_zero]
      exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ he => Or.inr he
  · refine (h ?_).elim
    simp only [mask, hi, ↓reduceIte, map_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ he => Or.inl he

theorem spatialRange_mask (S : Finset ↥D) (T : Finset ↥U) {s t : ℝ} (h : SpatialRange L v u s t) :
    SpatialRange L (mask v S) (mask u T) s t :=
  fun i j hij k l hik hjl => h i j hij k l (sharesSupport_of_mask hik) (sharesSupport_of_mask hjl)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem PairedInput.of_spatial_mask (S : Finset ↥D) (T : Finset ↥U) {M ℓ ℓ' : ℝ}
    (hv : SpatialCells L v) (hu : SpatialCells L u)
    (h : ∀ z : ℝ, 1 ≤ z → SpatialRange L v u z (M * (1 + z * (ℓ' / ℓ))))
    (h' : ∀ z : ℝ, 1 ≤ z → SpatialRange L u v z (M * (1 + z * (ℓ / ℓ')))) :
    PairedInput (mask v S) (mask u T) M ℓ ℓ' :=
  of_spatial (spatialCells_mask S hv) (spatialCells_mask T hu)
    (fun z hz => spatialRange_mask S T (h z hz)) (fun z hz => spatialRange_mask T S (h' z hz))

end UniqueCFT.Mixing
end
