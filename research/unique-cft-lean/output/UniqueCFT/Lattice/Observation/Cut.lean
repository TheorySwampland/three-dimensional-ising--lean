module

public import UniqueCFT.Lattice.Observation.LocalReport
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
Cuts formed by whole model cells. The input cells can straddle the cut.
The visibility condition on the exterior reports is inherited from the
original arrays, with no enlargement of the interaction radius.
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

/-- A cut respects a model cell if the entire direction lies on the
prescribed side of the Hilbert space decomposition. -/
structure WholeCut (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (v : ↥D → E) (S : Finset ↥D) : Prop where
  inside : ∀ i ∈ S, exterior L v i = 0
  outside : ∀ i ∉ S, interiorSignal L v i = 0

variable {L}

theorem WholeCut.orthogonal (h : WholeCut L v S) (hv : Signal.Orthogonal v) :
    Signal.Orthogonal (interiorSignal L v) := by
  intro i j hij
  by_cases hi : i ∈ S
  · have he : ⟪v i, v j⟫ = 0 := hv hij
    rw [← L.inner_map_map, WithLp.prod_inner_apply] at he
    change ⟪exterior L v i, exterior L v j⟫ +
      ⟪interiorSignal L v i, interiorSignal L v j⟫ = 0 at he
    rwa [h.inside i hi, inner_zero_left, zero_add] at he
  · rw [h.outside i hi, inner_zero_left]

theorem WholeCut.interactionRange (h : WholeCut L v S) (hvis : InteractionRange v a s t) :
    InteractionRange (exterior L v) (exterior L a) s t := by
  have he (i : ↥D) (j : ↥I) (hij : ⟪exterior L v i, exterior L a j⟫ ≠ 0) :
      ⟪v i, a j⟫ ≠ 0 := by
    by_cases hi : i ∈ S
    · exact False.elim (hij (by rw [h.inside i hi, inner_zero_left]))
    rw [← L.inner_map_map, WithLp.prod_inner_apply]
    change ⟪exterior L v i, exterior L a j⟫ +
      ⟪interiorSignal L v i, interiorSignal L a j⟫ ≠ 0
    rwa [h.outside i hi, inner_zero_left, add_zero]
  exact fun i j hdist k l hik hjl => hvis i j hdist k l (he _ _ hik) (he _ _ hjl)

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- For a cut by whole model cells the concentration hypotheses are
checked on the original arrays, except for orthogonality of the input
pieces retained by the cut. -/
theorem LocalReport.of_cut (h : WholeCut L v S)
    (hp : 1 ≤ 2 * p) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
    (hu : Signal.Orthogonal (interiorSignal L a))
    (ha' : ∀ k ∉ U, interiorSignal L a k = 0)
    (hvis : InteractionRange v a s (ℓ * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * s)
    (hdiam' : ∀ i j : ↥U, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * t)
    (hm : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t)
    (hsep : ∀ i ∈ S, ∀ j ∈ P, ⌊s⌋₊ < latticeRadius (j.val - i.val))
    (hz : ∀ i : ↥D, latticeRadius (i.val - m.val) ≤ n → i ∈ S) :
    LocalReport ν D (arrayFieldLaw v a) P m n ℓ d p :=
  LocalReport.of_split L hp hs ht hv ha (h.orthogonal hv) hu h.outside ha'
    (h.interactionRange hvis) hdiam hdiam' hm hi hsep (fun i hi => h.inside i (hz i hi))

end UniqueCFT.Observation.Gibbs
end
