module

public import UniqueCFT.Lattice.Observation.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Canonical separation of a family of orthogonal directions. We need
no assumption on the rank of the full family or on nonzero signals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixture
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Finset Site} {v : ↥D → E}

/-- The span of every model direction not used for the current report. -/
def exteriorSpan (v : ↥D → E) (S : Finset ↥D) : Submodule ℝ E :=
  Submodule.span ℝ (v '' {i | i ∉ S})

theorem exteriorSpan_orthogonal (hv : Signal.Orthogonal v) {S : Finset ↥D}
    {i : ↥D} (hi : i ∈ S) : v i ∈ (exteriorSpan v S)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro y hy
  refine Submodule.span_induction (p := fun x _ => ⟪v i, x⟫ = 0) ?_
    (inner_zero_right _) ?_ ?_ hy
  · rintro _ ⟨j, hj, rfl⟩
    exact hv (fun h => hj (h ▸ hi))
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_right, hx, mul_zero]

variable [FiniteDimensional ℝ E]

/-- Every subset of an orthogonal array admits a whole-cell cut. -/
theorem wholeCut_exteriorSpan (hv : Signal.Orthogonal v) (S : Finset ↥D) :
    WholeCut (exteriorSpan v S).orthogonalDecomposition v S := by
  constructor
  · intro i hi
    change ((exteriorSpan v S).orthogonalDecomposition (v i)).fst = 0
    rw [Submodule.fst_orthogonalDecomposition_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact exteriorSpan_orthogonal hv hi
  · intro i hi
    change ((exteriorSpan v S).orthogonalDecomposition (v i)).snd = 0
    rw [Submodule.snd_orthogonalDecomposition_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact (exteriorSpan v S).le_orthogonal_orthogonal
      (Submodule.subset_span ⟨i, hi, rfl⟩)

end UniqueCFT.Observation.Gibbs
end
