module

public import StressTensor.IsingIII.Tilt.Basic
public import StressTensor.IsingIII.Tilt.Boost.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A marked scalar uses one constant coefficient and a marked tensor
uses nine entire coefficients. The joint field identities are imposed
only at real rapidities, with the original test and vector domains. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField)
open scoped Topology

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Flatten the two output indices in the order used by the tensor law. -/
def tensorSlot (τ : JointField.TensorLabel 2 Λ) (b : Fin (3*3)) : Λ :=
  let rs : Fin 3 × Fin 3 := finProdFinEquiv.symm b
  τ rs.1 rs.2

def tensorCoefficient (v : Circle) (i j : Fin 3) (b : Fin (3*3)) (z : ℂ) : ℂ :=
  let rs : Fin 3 × Fin 3 := finProdFinEquiv.symm b
  path v z rs.1 i * path v z rs.2 j

theorem tensorSlot_pair (τ : JointField.TensorLabel 2 Λ) (r s : Fin 3) :
    tensorSlot τ (finProdFinEquiv (r,s)) = τ r s := by
  simp only [tensorSlot, Equiv.symm_apply_apply]

theorem tensorCoefficient_pair (v : Circle) (i j r s : Fin 3) (z : ℂ) :
    tensorCoefficient v i j (finProdFinEquiv (r,s)) z = path v z r i * path v z s j := by
  simp only [tensorCoefficient, Equiv.symm_apply_apply]

theorem tensorCoefficient_diff (v : Circle) (i j : Fin 3) (b : Fin (3*3)) :
    Differentiable ℂ (tensorCoefficient v i j b) := by
  let rs : Fin 3 × Fin 3 := finProdFinEquiv.symm b
  exact (path_diff v rs.1 i).mul (path_diff v rs.2 j)

variable {J : JointField 2 H Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {v : Circle} {U : ℝ → H ≃ₗᵢ[ℂ] H}

theorem scalar_transforms {A : Matrix (Fin 3) (Fin 3) ℝ} {V : H ≃ₗᵢ[ℂ] H}
    (h : J.TransformsScalar V A σ) :
    Transforms J V A σ (fun _ : Fin 1 => σ) (fun _ => 1) := by
  intro f g hg x y hxy
  rw [Fin.sum_univ_one, one_smul]
  exact h f g hg x y hxy

theorem tensor_transforms {t : ℝ} {V : H ≃ₗᵢ[ℂ] H}
    (h : J.TransformsTensor V (L v t) τ) (i j : Fin 3) :
    Transforms J V (L v t) (τ i j) (tensorSlot τ) (fun b => tensorCoefficient v i j b t) := by
  intro f g hg x y hxy
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [tensorSlot_pair, tensorCoefficient_pair, path_real]
  exact h f g hg x y hxy i j

theorem scalar_finite (h : ∀ t, J.TransformsScalar (U t) (L v t) σ) :
    FiniteAction J v U σ :=
  ⟨1, fun _ => σ, fun _ _ => 1, fun _ => analyticAt_const,
    Eventually.of_forall fun t => scalar_transforms (h t)⟩

theorem tensor_finite (h : ∀ t, J.TransformsTensor (U t) (L v t) τ) (i j : Fin 3) :
    FiniteAction J v U (τ i j) :=
  ⟨3*3, tensorSlot τ, tensorCoefficient v i j,
    fun b => (tensorCoefficient_diff v i j b).analyticAt 0,
    Eventually.of_forall fun t => tensor_transforms (h t) i j⟩

/-- The unitary is selected once for each real boost, before the choice
of label. The cover may have repeated labels. -/
theorem marked_of_lorentz
    (h : ∀ A, IsProperOrthochronous A → ∃ V, J.Preserves V ∧
      J.TransformsScalar V A σ ∧ J.TransformsTensor V A τ)
    (cover : ∀ l, l = σ ∨ ∃ i j, l = τ i j) : Marked J σ τ := by
  intro v
  choose U hU using fun t : ℝ => h (L v t) (L_proper v t)
  refine ⟨U, hU, ?_⟩
  intro l
  rcases cover l with rfl | ⟨i, j, rfl⟩
  · exact scalar_finite (fun t => (hU t).2.1)
  exact tensor_finite (fun t => (hU t).2.2) i j

end StressTensor.IsingIII.Tilt
end

open StressTensor.IsingIII.Tilt
set_option pp.proofs true

#check @QFTInfra.WightmanAxiom.JointField.TransformsScalar
#check @QFTInfra.WightmanAxiom.JointField.TransformsTensor
#check @L_proper
#check @path_real
#check @path_diff
#check @tensorSlot
#check @tensorCoefficient
#check @tensorSlot_pair
#check @tensorCoefficient_pair
#check @tensorCoefficient_diff
#check @scalar_transforms
#check @tensor_transforms
#check @scalar_finite
#check @tensor_finite
#check @marked_of_lorentz

#print axioms tensorSlot
#print axioms tensorCoefficient
#print axioms tensorSlot_pair
#print axioms tensorCoefficient_pair
#print axioms tensorCoefficient_diff
#print axioms scalar_transforms
#print axioms tensor_transforms
#print axioms scalar_finite
#print axioms tensor_finite
#print axioms marked_of_lorentz
