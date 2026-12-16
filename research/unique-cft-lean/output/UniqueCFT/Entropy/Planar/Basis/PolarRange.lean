module

public import UniqueCFT.Entropy.Planar.Matrix.Definition
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Polar phase of a bounded operator on a complex Hilbert space.
The initial subspace is the closure of the range of its modulus.
Neither injectivity nor closed range is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Polar

open ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : Op H)

theorem norm_modulus (x : H) : ‖a x‖ = ‖CFC.abs a x‖ := by
  have he : ⟪a x, a x⟫_ℂ = ⟪CFC.abs a x, CFC.abs a x⟫_ℂ := by
    rw [← adjoint_inner_right, ← adjoint_inner_right (CFC.abs a),
      ← star_eq_adjoint, ← star_eq_adjoint, (CFC.abs_nonneg a).star_eq,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, CFC.abs_mul_abs]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (a x), ← inner_self_eq_norm_sq (𝕜 := ℂ) (CFC.abs a x), he]

/-- Closed initial subspace. -/
def initial : Submodule ℂ H := (CFC.abs a).range.topologicalClosure

instance : CompleteSpace (initial a) :=
  (CFC.abs a).range.isClosed_topologicalClosure.isComplete.completeSpace_coe

/-- The modulus with codomain restricted to its closed range. -/
def modulus : H →ₗ[ℂ] initial a :=
  (CFC.abs a).toLinearMap.codRestrict (initial a) fun x =>
    (CFC.abs a).range.le_topologicalClosure ⟨x, rfl⟩

theorem dense_modulus : DenseRange (modulus a) := by
  change DenseRange (Set.inclusion subset_closure ∘ Set.rangeFactorization ⇑(CFC.abs a))
  exact ((denseRange_inclusion_iff subset_closure).2 Set.Subset.rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

/-- The canonical isometry on the initial space. -/
def isometry : initial a →ₗᵢ[ℂ] H :=
  a.toLinearMap.extendOfIsometry (e := modulus a) (dense_modulus a) (norm_modulus a)

theorem isometry_modulus (x : H) : isometry a (modulus a x) = a x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

/-- Extend the isometry by zero on the kernel. -/
def phase : Op H :=
  (isometry a).toContinuousLinearMap.comp (initial a).orthogonalProjectionOnto

theorem phase_initial (x : initial a) : phase a x = isometry a x := by
  change isometry a ((initial a).orthogonalProjectionOnto (x : H)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem phase_modulus (x : H) : phase a (CFC.abs a x) = a x :=
  (phase_initial a (modulus a x)).trans (isometry_modulus a x)

theorem phase_mul_abs : phase a * CFC.abs a = a :=
  ContinuousLinearMap.ext (phase_modulus a)

theorem initial_orthogonal : (initial a)ᗮ = (CFC.abs a).ker := by
  rw [initial, Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range,
    ← star_eq_adjoint, (CFC.abs_nonneg a).star_eq]

theorem phase_zero_iff (x : H) : phase a x = 0 ↔ a x = 0 := by
  change isometry a ((initial a).orthogonalProjectionOnto x) = 0 ↔ _
  rw [map_eq_zero_iff _ (isometry a).injective, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    initial_orthogonal, LinearMap.mem_ker]
  change CFC.abs a x = 0 ↔ _
  rw [← norm_eq_zero, ← norm_modulus, norm_eq_zero]

end UniqueCFT.Entropy.Planar.Polar
end
