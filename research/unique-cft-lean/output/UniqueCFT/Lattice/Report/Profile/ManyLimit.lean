module

public import UniqueCFT.Lattice.Report.Profile.PairMap
public import UniqueCFT.Analysis.Rigidity.Profile.Grid

/-! Real-coordinate convergence of all marked correlations at one
configuration. A change of coefficient ring preserves the exact
lattice samples and hence the corresponding correlations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Null Arc Rigidity.Profile
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] {A B Y E E' : Type}
    [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module B E']

def ManyLimit (ℓ : Local A Y →ₗ[A] A) (J : E →ₗ[A] Local A Y) (C : E ≃ₗ[A] E)
    (n : ℕ) (x : Config ι) (K : (ι → E) → A) : Prop :=
  ∀ u, RowLimit (fun j => ℓ (Far.bundle (fun i => shiftA A Y
    (placeGrid (cell n j x) i) (J ((C.symm.toLinearMap^j) (u i)))))) (K u)

variable [Module ℝ E] [Module ℝ E'] [FiniteDimensional ℝ B]
    {ℓ : Local A Y →ₗ[A] A} {ℓ' : Local B Y →ₗ[B] B}
    {J : E →ₗ[A] Local A Y} {J' : E' →ₗ[B] Local B Y}
    {C : E ≃ₗ[A] E} {C' : E' ≃ₗ[B] E'}

theorem ManyLimit.map {n : ℕ} {x : Config ι} {K : (ι → E) → A} {K' : (ι → E') → B}
    (h : ManyLimit ℓ J C n x K) (h' : ManyLimit ℓ' J' C' n x K')
    (π : A →ₐ[ℝ] B) (T : E →ₗ[ℝ] E')
    (hℓ : ∀ F, π (ℓ F) = ℓ' (π.toLinearMap.rTensor _ F))
    (hJ : ∀ u, π.toLinearMap.rTensor _ (J u) = J' (T u))
    (hC : ∀ u, T (C u) = C' (T u)) (u : ι → E) :
    π (K u) = K' (fun i => T (u i)) := by
  refine RowLimit.unique ?_ (h' (fun i => T (u i)))
  intro l
  apply (h u (l.comp π.toLinearMap)).congr
  intro j
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hℓ]
  apply congrArg l
  apply congrArg ℓ'
  refine eval_ext fun y => ?_
  simp only [Differential.eval_tensor,Far.eval_bundle,AlgHom.toLinearMap_apply,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [←AlgHom.toLinearMap_apply,←Differential.eval_tensor,Far.tensor_shift,hJ,
    inverse_power_map T hC]

end UniqueCFT.Report.Profile
end
