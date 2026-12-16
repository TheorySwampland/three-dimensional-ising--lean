module

public import UniqueCFT.Lattice.Report.Arc.Differential
public import UniqueCFT.Lattice.Report.Arc.Product

/-! Projection and derivative of a marked operator along an arc. Both
resulting operators are linear over the lower coefficient algebra,
including when their input acts on an infinite-dimensional space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Differential

open TensorProduct QFTModel.Ising3D Null
open scoped TensorProduct

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (D : Differential A B)
    {H E K : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup K] [Module ℝ K]

def lowerMap (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) :
    (B ⊗[ℝ] H) →ₗ[B] B ⊗[ℝ] E :=
  (D.project.toLinearMap.rTensor E ∘ₗ F.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ A H 1).liftBaseChange B

def dotMap (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) :
    (B ⊗[ℝ] H) →ₗ[B] B ⊗[ℝ] E :=
  (D.dot.rTensor E ∘ₗ F.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ A H 1).liftBaseChange B

theorem lowerMap_tmul (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) (b : B) (x : H) :
    D.lowerMap F (b ⊗ₜ[ℝ] x) = b • D.project.toLinearMap.rTensor E (F (1 ⊗ₜ[ℝ] x)) := rfl

theorem dotMap_tmul (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) (b : B) (x : H) :
    D.dotMap F (b ⊗ₜ[ℝ] x) = b • D.dot.rTensor E (F (1 ⊗ₜ[ℝ] x)) := rfl

theorem project_smul (a : A) (z : A ⊗[ℝ] E) :
    D.project.toLinearMap.rTensor E (a • z) =
      D.project a • D.project.toLinearMap.rTensor E z := by
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [smul_tmul',smul_eq_mul,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_mul]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem dot_smul (a : A) (z : A ⊗[ℝ] E) :
    D.dot.rTensor E (a • z) =
      D.dot a • D.project.toLinearMap.rTensor E z + D.project a • D.dot.rTensor E z := by
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [smul_tmul',smul_eq_mul,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,D.leibniz,add_tmul]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,map_add,smul_add,smul_add]; abel

theorem lower_apply (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) (x : A ⊗[ℝ] H) :
    D.project.toLinearMap.rTensor E (F x) = D.lowerMap F (D.project.toLinearMap.rTensor H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.rTensor_tmul,lowerMap_tmul,tmul_eq_smul_one_tmul,map_smul,project_smul]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem dot_apply (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) (x : A ⊗[ℝ] H) :
    D.dot.rTensor E (F x) =
      D.dotMap F (D.project.toLinearMap.rTensor H x) + D.lowerMap F (D.dot.rTensor H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,dotMap_tmul,lowerMap_tmul,
      tmul_eq_smul_one_tmul,map_smul,dot_smul,add_comm]
    rfl
  | add x y hx hy => simp only [map_add,hx,hy]; abel

theorem lower_comp (G : (A ⊗[ℝ] E) →ₗ[A] A ⊗[ℝ] K) (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) :
    D.lowerMap (G ∘ₗ F) = D.lowerMap G ∘ₗ D.lowerMap F := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [lowerMap_tmul,LinearMap.comp_apply,lower_apply,LinearMap.comp_apply,lowerMap_tmul,map_smul]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem dot_comp (G : (A ⊗[ℝ] E) →ₗ[A] A ⊗[ℝ] K) (F : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) :
    D.dotMap (G ∘ₗ F) = (D.dotMap G ∘ₗ D.lowerMap F) + (D.lowerMap G ∘ₗ D.dotMap F) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [dotMap_tmul,LinearMap.comp_apply,dot_apply,smul_add,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,lowerMap_tmul,dotMap_tmul,map_smul,map_smul]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem lower_id :
    D.lowerMap (LinearMap.id : Module.End A (A ⊗[ℝ] H)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [lowerMap_tmul,LinearMap.id_apply,LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply,map_one,smul_tmul',smul_eq_mul,mul_one]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem lower_prod [FiniteDimensional ℝ B] {Y : Type} (f g : A ⊗[ℝ] ↥(localized Y)) :
    D.project.toLinearMap.rTensor _ (prod A Y f g) =
      prod B Y (D.project.toLinearMap.rTensor _ f) (D.project.toLinearMap.rTensor _ g) := by
  apply eval_ext
  intro x
  simp only [eval_tensor,eval_prod,AlgHom.toLinearMap_apply,map_mul]

theorem dot_prod [FiniteDimensional ℝ B] {Y : Type} (f g : A ⊗[ℝ] ↥(localized Y)) :
    D.dot.rTensor _ (prod A Y f g) =
      prod B Y (D.dot.rTensor _ f) (D.project.toLinearMap.rTensor _ g) +
      prod B Y (D.project.toLinearMap.rTensor _ f) (D.dot.rTensor _ g) := by
  apply eval_ext
  intro x
  simp only [eval_tensor,eval_prod,map_add,AlgHom.toLinearMap_apply,D.leibniz]

end UniqueCFT.Report.Arc.Differential
end
