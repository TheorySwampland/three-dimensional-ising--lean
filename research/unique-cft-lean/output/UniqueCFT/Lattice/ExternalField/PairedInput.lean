module

public import UniqueCFT.Lattice.ExternalField.BandInput
import Mathlib.Tactic.Linarith

/-!
# Visibility in both grids

For a product of several band costs, each band must read nearby input
sites, and different bands must read separated input sites. The two
directions of the same metric estimate supply these two properties.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Observation Observation.Gibbs Overlap MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace

variable {D I : Finset Site} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {M ℓ ℓ' : ℝ}

/-- The two grid spacings are compared in units of their own observation
lengths. The additive one in the diameter estimates permits rounding. -/
structure PairedInput (v : ↥D → E) (u : ↥I → E) (M ℓ ℓ' : ℝ) : Prop
    extends BandInput v u M ℓ ℓ' where
  forward : ∀ z : ℝ, 1 ≤ z → InteractionRange v u z (M * (1 + 2 * z * (ℓ' / ℓ)))
  reverse : ∀ z : ℝ, 1 ≤ z → InteractionRange u v z (M * (1 + 2 * z * (ℓ / ℓ')))

theorem PairedInput.of_coordinates {ι : Type} [Fintype ι]
    {v : ↥D → EuclideanSpace ℝ ι} {u : ↥I → EuclideanSpace ℝ ι}
    (hv : SeparateCells v) (hu : SeparateCells u)
    (h : ∀ z : ℝ, 1 ≤ z → CellRange v u z (M * (1 + z * (ℓ' / ℓ))))
    (h' : ∀ z : ℝ, 1 ≤ z → CellRange u v z (M * (1 + z * (ℓ / ℓ')))) :
    PairedInput v u M ℓ ℓ' :=
  ⟨BandInput.of_coordinates hv hu h,
    fun z hz => (h (2 * z) (by linarith only [hz])).interactions le_rfl,
    fun z hz => (h' (2 * z) (by linarith only [hz])).interactions le_rfl⟩

theorem PairedInput.of_spatial {X : Type} [MeasurableSpace X] {μ : Measure X}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥D → E} {u : ↥I → E}
    (hv : SpatialCells L v) (hu : SpatialCells L u)
    (h : ∀ z : ℝ, 1 ≤ z → SpatialRange L v u z (M * (1 + z * (ℓ' / ℓ))))
    (h' : ∀ z : ℝ, 1 ≤ z → SpatialRange L u v z (M * (1 + z * (ℓ / ℓ')))) :
    PairedInput v u M ℓ ℓ' :=
  ⟨BandInput.of_spatial hv hu h,
    fun z hz => (h (2 * z) (by linarith only [hz])).interactions le_rfl,
    fun z hz => (h' (2 * z) (by linarith only [hz])).interactions le_rfl⟩

/-- With matched grids and an orthogonal model the two visibility
bounds follow from orthogonality alone. -/
theorem PairedInput.of_matched {v : ↥D → E} (hv : Signal.Orthogonal v) (hℓ : 0 < ℓ) :
    PairedInput v v 1 ℓ ℓ := by
  have h : ∀ z : ℝ, 1 ≤ z → InteractionRange v v z (1 * (1 + 2 * z * (ℓ / ℓ))) := by
    intro z _ i j hij k l hik hjl
    have hik' : i = k := by_contra fun hn => hik (hv hn)
    have hjl' : j = l := by_contra fun hn => hjl (hv hn)
    subst k l
    rw [div_self hℓ.ne', mul_one, one_mul]
    linarith only [hij]
  refine ⟨⟨hv, hv, ?_⟩, h, h⟩
  intro ν o m r t b s d T τ p hp hb hs hd ht hm _ _ hu _
  exact LocalReport.of_matched_patch hp hb hs hd ht hm hv hu

end UniqueCFT.Mixing
end
