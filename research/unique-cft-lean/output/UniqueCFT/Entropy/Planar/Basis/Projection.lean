module

public import UniqueCFT.Entropy.Planar.Matrix.Definition
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import UniqueCFT.Geometry.Wedge.Translation

/-! Monotone strong limits of projections in a concrete von Neumann
algebra. The limit is the projection onto the closed linear span of
the ranges. No separability assumption on the representation is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} {ι : Type*}

def projectionJoin (P : ι → Op H) : Op H :=
  (⨆ i, (P i).range).topologicalClosure.starProjection

theorem projectionJoin_proj (P : ι → Op H) : IsStarProjection (projectionJoin P) :=
  isStarProjection_starProjection

section Directed

variable [Preorder ι] {P : ι → Op H}

theorem tendsto_projectionJoin (hp : ∀ i, IsStarProjection (P i))
    (hu : ∀ i j, i ≤ j → P j * P i = P i) (x : H) :
    Tendsto (fun i => P i x) atTop (𝓝 (projectionJoin P x)) := by
  let U i := (P i).range
  have hm : Monotone U := by
    intro i j hij y hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨P i z, DFunLike.congr_fun (hu i j hij) z⟩
  choose hU he using fun i => isStarProjection_iff_eq_starProjection_range.mp (hp i)
  let : ∀ i, (U i).HasOrthogonalProjection := hU
  apply (Submodule.starProjection_tendsto_closure_iSup U hm x).congr
  exact fun i => DFunLike.congr_fun (he i).symm x

theorem projectionJoin_mem [NeBot (atTop : Filter ι)]
    (hm : ∀ i, P i ∈ S) (hp : ∀ i, IsStarProjection (P i))
    (hu : ∀ i j, i ≤ j → P j * P i = P i) :
    projectionJoin P ∈ S :=
  Geometry.Wedge.mem_of_strong (Eventually.of_forall hm) (tendsto_projectionJoin hp hu)

end Directed

theorem exists_projection_limit {P : ℕ → Op H} (hm : ∀ n, P n ∈ S)
    (hp : ∀ n, IsStarProjection (P n)) (hu : ∀ i j, i ≤ j → P j * P i = P i) :
    ∃ a : Op H, a ∈ S ∧ ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (a x)) :=
  ⟨projectionJoin P, projectionJoin_mem hm hp hu, tendsto_projectionJoin hp hu⟩

end UniqueCFT.Entropy.Planar
end
