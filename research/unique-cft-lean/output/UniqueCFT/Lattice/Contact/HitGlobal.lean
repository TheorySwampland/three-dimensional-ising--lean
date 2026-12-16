module

public import UniqueCFT.Lattice.Contact.HitCut
public import UniqueCFT.Lattice.ExternalField.BulkArray

/-! Construct the global projection experiment from a single orthogonal
model array. The latent input can be arbitrary, including a different
grid. No local cut or dose upper bound is needed for this estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Observation Erasure Overlap
open Observation.Gibbs Observation.Mixture IsingI.BoxHit
open scoped RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {D I : Finset Site} {v : ↥D → E} (a : ↥I → E) {ν : CriticalState}
    {o : Site} {r R d s : ℕ} {δ : ℝ}

/-- A full array whose directions at reporting sites remain unaltered
by the decomposition already realizes the required global field law. -/
theorem BulkReport.of_cut {B F : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)} {S : Finset ↥D}
    (hv : Signal.Orthogonal v) (hcut : WholeCut L v S)
    (hsep : ∀ i ∈ S, r + d ≤ latticeRadius (i.val - o)) (hc : reportSet D o r R d ⊆ S)
    (hdose : ∀ i ∈ reportSet D o r R d, δ ≤ (s : ℝ)^3 * density ν s * ‖v i‖^2) :
    BulkReport ν D (arrayFieldLaw v a) o r R d s δ := by
  refine BulkReport.of_array L v a S hsep hc hcut.outside
    (restrict_orthogonal (hcut.orthogonal hv) S) ?_
  intro i hi
  have he := dose_split L v S hcut.outside i
  rw [hcut.inside _ (hc hi), norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    interior_extend L v S hcut.outside] at he
  exact (hdose _ hi).trans_eq (by rw [he])

/-- Lower dose on the actual reporting set suffices. Construct the cut
by orthogonal decomposition against all the unused model directions. -/
theorem BulkReport.of_arrayFieldLaw (hv : Signal.Orthogonal v)
    (hdose : ∀ i ∈ reportSet D o r R d, δ ≤ (s : ℝ)^3 * density ν s * ‖v i‖^2) :
    BulkReport ν D (arrayFieldLaw v a) o r R d s δ := by
  let S := reportSet D o r R d
  exact of_cut a hv (wholeCut_exteriorSpan hv S)
    (fun _ hi => (mem_reportSet.mp hi).1) (Finset.Subset.refl _) hdose

end UniqueCFT.Mixing
end
