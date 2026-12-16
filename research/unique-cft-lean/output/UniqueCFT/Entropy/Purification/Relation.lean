module

public import UniqueCFT.Entropy.Purification.Graph

/-! The complex orbit of a pair of vectors is invariant under all
diagonal tests and their adjoints. The off-diagonal projection block
therefore belongs to the rectangular commutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open Amplification
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι]

/-- The representation on the direct sum of the original and amplified spaces. -/
def simultaneous (ι : Type*) [Fintype ι] (X : H →L[ℂ] H) : Pair ι H →L[ℂ] Pair ι H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H (Space ι H)).symm.toContinuousLinearMap.comp
    ((X.prodMap (diag ι X)).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H
      (Space ι H)).toContinuousLinearMap)

theorem simultaneous_pair (X : H →L[ℂ] H) (ξ : H) (z : Space ι H) :
    simultaneous ι X (pair ξ z) = pair (X ξ) (diag ι X z) := rfl

variable [CompleteSpace H]

theorem simultaneous_star (X : H →L[ℂ] H) (u v : Pair ι H) :
    ⟪simultaneous ι X u, v⟫_ℂ = ⟪u, simultaneous ι (star X) v⟫_ℂ := by
  change ⟪X u.fst, v.fst⟫_ℂ + ⟪diag ι X u.snd, v.snd⟫_ℂ =
    ⟪u.fst, star X v.fst⟫_ℂ + ⟪u.snd, diag ι (star X) v.snd⟫_ℂ
  rw [diag_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

/-- Unclosed orbit. No separation assumption is imposed on either vector. -/
def relation (M : VonNeumannAlgebra H) (ξ : H) (z : Space ι H) :
    Submodule ℂ (Pair ι H) where
  carrier := {u | ∃ X ∈ M, pair (X ξ) (diag ι X z) = u}
  zero_mem' := ⟨0, zero_mem M, rfl⟩
  add_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    exact ⟨X+Y, add_mem hX hY, rfl⟩
  smul_mem' := by
    rintro a _ ⟨X,hX,rfl⟩
    exact ⟨a • X, M.toStarSubalgebra.smul_mem hX a, rfl⟩

variable {M : VonNeumannAlgebra H} {X : H →L[ℂ] H} {ξ : H} {z : Space ι H}

theorem pair_mem (M : VonNeumannAlgebra H) (ξ : H) (z : Space ι H) :
    pair ξ z ∈ (relation M ξ z).topologicalClosure :=
  subset_closure (show _ ∈ (relation M ξ z : Set (Pair ι H)) from ⟨1, one_mem M, rfl⟩)

theorem simultaneous_mem (hx : X ∈ M) {u : Pair ι H}
    (hu : u ∈ (relation M ξ z).topologicalClosure) :
    simultaneous ι X u ∈ (relation M ξ z).topologicalClosure := by
  refine closure_minimal ?_ (isClosed_closure.preimage (simultaneous ι X).continuous) hu
  rintro _ ⟨Y,hy,rfl⟩
  apply subset_closure
  exact ⟨X * Y, mul_mem hx hy, rfl⟩

/-- The orthogonal projection of the closed orbit commutes with the
simultaneous representation. -/
theorem projection_simultaneous (hx : X ∈ M) (ξ : H) (z : Space ι H) (u : Pair ι H) :
    (relation M ξ z).topologicalClosure.starProjection (simultaneous ι X u) =
      simultaneous ι X ((relation M ξ z).topologicalClosure.starProjection u) := by
  let S := (relation M ξ z).topologicalClosure
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (simultaneous_mem hx (S.starProjection_apply_mem u))
  intro v hv
  rw [← map_sub, simultaneous_star]
  exact Submodule.starProjection_inner_eq_zero _ _ (simultaneous_mem (star_mem hx) hv)

/-- Upper right block of the projection. -/
def offDiagonal (M : VonNeumannAlgebra H) (ξ : H) (z : Space ι H) : Space ι H →L[ℂ] H :=
  let ι₂ := (WithLp.prodContinuousLinearEquiv 2 ℂ H (Space ι H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ H (Space ι H))
  (WithLp.fstL 2 ℂ H (Space ι H)).comp
    ((relation M ξ z).topologicalClosure.starProjection.comp ι₂)

theorem offDiagonal_apply (M : VonNeumannAlgebra H) (ξ : H) (z η : Space ι H) :
    offDiagonal M ξ z η =
      ((relation M ξ z).topologicalClosure.starProjection (pair 0 η)).fst := rfl

theorem offDiagonal_mem (M : VonNeumannAlgebra H) (ξ : H) (z : Space ι H) :
    offDiagonal M ξ z ∈ intertwiners ι M := by
  intro X hx η
  have he := projection_simultaneous hx ξ z (pair 0 η)
  rw [simultaneous_pair, map_zero] at he
  exact congrArg WithLp.fst he

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
