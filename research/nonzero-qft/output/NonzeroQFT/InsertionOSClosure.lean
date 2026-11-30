module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! A symmetric operator on a pre-Hilbert space gives a closable operator on its completion. -/

@[expose] public section
noncomputable section

open UniformSpace

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Regard a linear endomorphism of the core as an operator on the completion whose domain is
the image of the core. -/
def completionOperator (T : X →ₗ[ℂ] X) : Completion X →ₗ.[ℂ] Completion X :=
  let i : X →ₗᵢ[ℂ] Completion X := Completion.toComplₗᵢ
  { domain := i.toLinearMap.range
    toFun := i.toLinearMap.comp (T.comp (LinearEquiv.ofInjective i.toLinearMap i.injective).symm.toLinearMap) }

theorem completionOperator_domain (T : X →ₗ[ℂ] X) :
    (completionOperator T).domain = (Completion.toComplₗᵢ : X →ₗᵢ[ℂ] Completion X).toLinearMap.range :=
  rfl

theorem completionOperator_mem_domain (T : X →ₗ[ℂ] X) (x : X) :
    (x : Completion X) ∈ (completionOperator T).domain :=
  ⟨x, rfl⟩

@[simp] theorem completionOperator_apply_coe (T : X →ₗ[ℂ] X) (x : X)
    (hx : (x : Completion X) ∈ (completionOperator T).domain) :
    completionOperator T ⟨(x : Completion X), hx⟩ = (T x : Completion X) := by
  let i : X →ₗᵢ[ℂ] Completion X := Completion.toComplₗᵢ
  let e := LinearEquiv.ofInjective i.toLinearMap i.injective
  change i (T (e.symm (e x))) = i (T x)
  rw [e.symm_apply_apply]

/-- The embedded core is dense in the completion. -/
theorem dense_completionOperator_domain (T : X →ₗ[ℂ] X) :
    Dense ((completionOperator T).domain : Set (Completion X)) := by
  rw [completionOperator_domain, LinearMap.coe_range]
  exact Completion.denseRange_coe

/-- A symmetric endomorphism of the core is a formal adjoint of itself on the completion. -/
theorem completionOperator_isFormalAdjoint {T : X →ₗ[ℂ] X} (hT : T.IsSymmetric) :
    (completionOperator T).IsFormalAdjoint (completionOperator T) := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  simpa only [LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ,
    completionOperator_apply_coe, Completion.inner_coe] using hT x y

/-- The closed Hilbert-space adjoint extends the symmetric operator on its dense core. -/
theorem completionOperator_isClosable {T : X →ₗ[ℂ] X} (hT : T.IsSymmetric) :
    (completionOperator T).IsClosable := by
  have hdense := dense_completionOperator_domain T
  exact (LinearPMap.adjoint_isClosed hdense).isClosable.leIsClosable
    (LinearPMap.IsFormalAdjoint.le_adjoint hdense (completionOperator_isFormalAdjoint hT))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
