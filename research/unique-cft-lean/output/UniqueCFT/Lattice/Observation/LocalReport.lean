module

public import UniqueCFT.Lattice.Observation.ArrayLaw
public import UniqueCFT.Lattice.Contact.HitArray

/-!
A local report for one fixed full field law. The orthogonal decomposition
may depend on the patch. The input and model cell arrays are unrelated
except for a geometric bound on which sites can see each other.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory ProbabilityTheory Gaussian Overlap Erasure Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {B F : Type} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D I : Finset Site} (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F))

variable {ν : CriticalState} {v : ↥D → E} {a : ↥I → E} {S P : Finset ↥D} {U : Finset ↥I}
    {s t ℓ d p : ℝ} {m : ↥D} {n : ℕ}

/-- Orthogonality on the full space and on one part forces orthogonality
on the other part. -/
theorem exterior_orthogonal (hv : Signal.Orthogonal v)
    (hw : Signal.Orthogonal (interiorSignal L v)) :
    Signal.Orthogonal (exterior L v) := by
  intro i j hij
  have he : ⟪v i, v j⟫ = 0 := hv hij
  rw [← L.inner_map_map, WithLp.prod_inner_apply] at he
  change ⟪exterior L v i, exterior L v j⟫ + ⟪interiorSignal L v i, interiorSignal L v j⟫ = 0 at he
  rwa [hw hij, add_zero] at he

theorem dose_split_scaled (hv : ∀ i ∉ S, interiorSignal L v i = 0) (hp : 1 ≤ 2 * p) (i : ↥D) :
    ‖exterior L v i‖ ^ 2 + 2 * p *
      ‖extendDirection (fun j : ↥S => interiorSignal L v j.val) i‖ ^ 2 ≤ 2 * p * ‖v i‖ ^ 2 := by
  rw [← dose_split L v S hv i, mul_add]
  exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg _) hp) _

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- An arbitrary cut that preserves orthogonality of the two interior
arrays and has no exterior model direction in the erased buffer. -/
theorem LocalReport.of_split (hp : 1 ≤ 2 * p) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
    (hw : Signal.Orthogonal (interiorSignal L v))
    (hu : Signal.Orthogonal (interiorSignal L a))
    (hv' : ∀ i ∉ S, interiorSignal L v i = 0)
    (ha' : ∀ k ∉ U, interiorSignal L a k = 0)
    (hvis : InteractionRange (exterior L v) (exterior L a) s (ℓ * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * s)
    (hdiam' : ∀ i j : ↥U, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * t)
    (hm : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t)
    (hsep : ∀ i ∈ S, ∀ j ∈ P, ⌊s⌋₊ < latticeRadius (j.val - i.val))
    (hz : ∀ i : ↥D, latticeRadius (i.val - m.val) ≤ n → exterior L v i = 0) :
    LocalReport ν D (arrayFieldLaw v a) P m n ℓ d p := by
  refine LocalReport.mk (S := S) (U := U) hs ht
    (measurable_field_id (exterior L v)) (exterior_orthogonal L hv hw)
    (exterior_orthogonal L ha hu) (restrict_orthogonal hw S) (restrict_orthogonal hu U)
    hvis hdiam hdiam' (fun i => (dose_split_scaled L hv' hp i).trans (hm i)) ?_ hsep
    (fun _ _ _ _ _ => field_id _ _ _) ?_ (arrayFieldLaw_split L v a S U hv' ha')
  · intro k
    rw [dose_split L a U ha']
    exact hi k
  · intro b i h
    rw [field_id, hz i h, inner_zero_left]

end UniqueCFT.Observation.Gibbs
end
