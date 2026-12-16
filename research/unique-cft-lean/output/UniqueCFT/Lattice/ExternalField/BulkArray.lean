module

public import UniqueCFT.Lattice.ExternalField.BulkReport
public import UniqueCFT.Lattice.Observation.ArrayLaw

/-!
# Bulk reports for a split finite-dimensional observation

The model and input arrays can use different finite lattices. Only
the interior directions of the model need the lower dose bound;
the input array may be arbitrary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density)
open Observation Gibbs Mixture Overlap
open MeasureTheory
open scoped Classical RealInnerProductSpace

variable {B E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {D I : Finset Site} {ν : CriticalState} {o : Site} {r R d s : ℕ} {δ : ℝ}

/-- The common field law is represented by a conditional mixture after
splitting into the exterior record and the interior directions. -/
theorem BulkReport.of_array (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F))
    (v : ↥D → E) (a : ↥I → E) (S : Finset ↥D)
    (hsep : ∀ i ∈ S, r + d ≤ latticeRadius (i.val - o))
    (hc : reportSet D o r R d ⊆ S)
    (hv : ∀ i ∉ S, interiorSignal L v i = 0)
    (hw : Signal.Orthogonal (fun i : ↥S => interiorSignal L v i.val))
    (hdose : ∀ i ∈ reportSet D o r R d,
      δ ≤ (s : ℝ) ^ 3 * density ν s * ‖interiorSignal L v i‖ ^ 2) :
    BulkReport ν D (arrayFieldLaw v a) o r R d s δ := by
  let U : Finset ↥I := Finset.univ
  exact BulkReport.mk S hsep hc (field id (exterior L v)) (measurable_field_id _)
    _ hw (fun i hi => hdose i.val hi) (inputLaw (exterior L a))
    (exteriorPrior (exterior L a))
    (Signal.linear (fun k : ↥U => interiorSignal L a k.val) (spin Subtype.val))
    (measurable_exteriorPrior _) (exteriorPrior_nonneg _) (exteriorPrior_sum _)
    (arrayFieldLaw_split L v a S U hv (by simp [U]))

end UniqueCFT.Mixing
end
