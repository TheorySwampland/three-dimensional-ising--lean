module

public import UniqueCFT.Lattice.Contact.HitCut

/-!
The matched input case needs only abstract orthogonality. For every selected
family, take the span of its complement as the exterior space. Both invisible
directions and zero signal vectors are allowed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory Overlap Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped InnerProductSpace RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Finset Site} {v : ↥D → E} {S P : Finset ↥D}

variable [MeasurableSpace E] [BorelSpace E] {ν : CriticalState} {s ℓ d p : ℝ}
    {m : ↥D} {n : ℕ}

/-- Construct a local report for the matched law using a single finite
window, with no assumption on the choice of a Hilbert basis. -/
theorem LocalReport.of_matched (hp : 1 ≤ 2 * p) (hs : 1 ≤ s) (hℓ : 2 ≤ ℓ)
    (hv : Signal.Orthogonal v)
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * s)
    (hm : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ d / varianceScale ν s)
    (hsep : ∀ i ∈ S, ∀ j ∈ P, ⌊s⌋₊ < latticeRadius (j.val - i.val))
    (hz : ∀ i : ↥D, latticeRadius (i.val - m.val) ≤ n → i ∈ S) :
    LocalReport ν D (arrayFieldLaw v v) P m n ℓ d p := by
  have h := wholeCut_exteriorSpan hv S
  exact LocalReport.of_cut h hp hs hs hv hv (h.orthogonal hv) h.outside
    (interactionRange_self hv hℓ hs) hdiam hdiam hm
    (fun i => (le_mul_of_one_le_left (sq_nonneg _) hp).trans (hm i)) hsep hz

end UniqueCFT.Observation.Gibbs
end
