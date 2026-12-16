module

public import UniqueCFT.Lattice.Contact.HitSpatial
import Mathlib.Tactic.Linarith

/-!
# Local observations in two different grids

The model and input are read through the same finite-dimensional noise.
A local report can be built when the input cells touched by a model patch
fit in the permitted input diameter. Both coordinate and spatial cells
provide this construction, including cells that straddle the cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation Observation.Gibbs Overlap MeasureTheory

variable {D I : Finset Site} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {M ℓ ℓ' : ℝ}

/-- The local splitting property used to treat mismatched grids.
Lengths `ℓ` and `ℓ'` represent the same observation scale on the two
grids. The additive one allows for cell rounding. -/
structure BandInput (v : ↥D → E) (u : ↥I → E) (M ℓ ℓ' : ℝ) : Prop where
  orthogonal : Signal.Orthogonal v
  input_orthogonal : Signal.Orthogonal u
  patch : ∀ {ν : CriticalState} {o : Site} {m : ↥D} {r t b s d : ℕ} {T τ p : ℝ},
    1 < p → 1 ≤ b → 0 < s → b * s < d → r + 2 * d ≤ t → m ∈ surface D o t → 1 ≤ T →
    M * (1 + 2 * ((b * s : ℕ) : ℝ) * (ℓ' / ℓ)) ≤ 2 * T →
    (∀ i, 2 * p * ‖v i‖ ^ 2 ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ)) →
    (∀ i, ‖u i‖ ^ 2 ≤ τ / varianceScale ν T) →
    LocalReport ν D (arrayFieldLaw v u) (surface D o r) m (b * s) 2 τ p

/-- Coordinate cells with bounded physical visibility. -/
theorem BandInput.of_coordinates {ι : Type} [Fintype ι]
    {v : ↥D → EuclideanSpace ℝ ι} {u : ↥I → EuclideanSpace ℝ ι}
    (hv : SeparateCells v) (hu : SeparateCells u)
    (h : ∀ z : ℝ, 1 ≤ z → CellRange v u z (M * (1 + z * (ℓ' / ℓ)))) :
    BandInput v u M ℓ ℓ' := by
  refine ⟨hv.orthogonal, hu.orthogonal, ?_⟩
  intro ν o m r t b s d T τ p hp hb hs hd ht hm hT hwidth hupper hupper'
  have hb' : 1 ≤ ((b * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hb hs
  exact LocalReport.of_coordinates_patch hp hb hs hd ht hm hT hv hu
    (fun i j hij k l hik hjl => (h _ (by linarith only [hb']) i j hij k l hik hjl).trans hwidth)
    hupper hupper'

/-- Spatial profiles in a common real L² space. Support conditions
are interpreted up to null sets. -/
theorem BandInput.of_spatial {X : Type} [MeasurableSpace X] {μ : Measure X}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥D → E} {u : ↥I → E}
    (hv : SpatialCells L v) (hu : SpatialCells L u)
    (h : ∀ z : ℝ, 1 ≤ z → SpatialRange L v u z (M * (1 + z * (ℓ' / ℓ)))) :
    BandInput v u M ℓ ℓ' := by
  refine ⟨hv.orthogonal, hu.orthogonal, ?_⟩
  intro ν o m r t b s d T τ p hp hb hs hd ht hm hT hwidth hupper hupper'
  have hb' : 1 ≤ ((b * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hb hs
  exact LocalReport.of_spatialRange_patch hp hb hs hd ht hm hT hv hu
    (fun i j hij k l hik hjl => (h _ (by linarith only [hb']) i j hij k l hik hjl).trans hwidth)
    hupper hupper'

end UniqueCFT.Mixing
end
