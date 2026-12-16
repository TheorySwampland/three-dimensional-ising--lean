module

public import UniqueCFT.Lattice.Report.Arc.Commutator

/-! Compression of the differentiated identity to a constant invariant
subspace. The inclusion and projection themselves contribute no terms
to the derivative over the lower ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Filter TensorProduct
open scoped TensorProduct Topology

variable {A B H E Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
    (D : Differential A B)

theorem Differential.lower_constant (j : E →ₗ[ℝ] H) :
    D.lowerMap (j.baseChange A) = j.baseChange B := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [D.lowerMap_tmul,LinearMap.baseChange_tmul,LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply,map_one,smul_tmul',smul_eq_mul,mul_one]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem Differential.dot_constant (j : E →ₗ[ℝ] H) :
    D.dotMap (j.baseChange A) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [D.dotMap_tmul,LinearMap.baseChange_tmul,LinearMap.rTensor_tmul,
      D.dot_one,zero_tmul,smul_zero,LinearMap.zero_apply]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

variable (j : E →ₗ[ℝ] H) (π : H →ₗ[ℝ] E)
    (L : Local B Y →ₗ[B] Mark B H) (M : Mark A H →ₗ[A] Local A Y)
    (C : Module.End A (Mark A H)) (V : Local B Y)

theorem connection_project (χ : Site →₀ ℝ) (x : Mark B E) :
    connection D ((π.baseChange B).comp L) (M.comp (j.baseChange A)) V χ x =
      π.baseChange B (connection D L M V χ (j.baseChange B x)) := by
  simp only [connection,LinearMap.comp_apply,covariant_apply,D.dot_comp,D.lower_comp,
    D.dot_constant,D.lower_constant,LinearMap.add_apply,LinearMap.zero_apply,map_zero,add_zero]

theorem project_commutator {χ : ℕ → Site →₀ ℝ}
    (hp : ∀ y, π.baseChange B (D.lowerMap C y) =
      π.baseChange B (D.lowerMap C (j.baseChange B (π.baseChange B y))))
    (hi : ∀ y, j.baseChange B (π.baseChange B (D.lowerMap C (j.baseChange B y))) =
      D.lowerMap C (j.baseChange B y))
    (ht : ∀ (x : Mark B H) (l : Mark B H →ₗ[ℝ] ℝ),
      Tendsto (fun k => l ((D.lowerMap C * connection D L M V (χ (k+1)) -
        connection D L M V (χ k) * D.lowerMap C) x)) atTop (𝓝 (l (D.dotMap C x))))
    (x : Mark B E) (l : Mark B E →ₗ[ℝ] ℝ) :
    let C' := (π.baseChange A).comp (C.comp (j.baseChange A))
    let M' := M.comp (j.baseChange A)
    let L' := (π.baseChange B).comp L
    Tendsto (fun k => l ((D.lowerMap C' * connection D L' M' V (χ (k+1)) -
      connection D L' M' V (χ k) * D.lowerMap C') x)) atTop (𝓝 (l (D.dotMap C' x))) := by
  dsimp only
  have he := ht (j.baseChange B x) (l.comp ((π.baseChange B).restrictScalars ℝ))
  simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,LinearMap.sub_apply,
    mul_apply_eq_comp,map_sub] at he
  simp only [D.dot_comp,D.lower_comp,D.dot_constant,D.lower_constant,LinearMap.comp_apply,
    LinearMap.add_apply,LinearMap.zero_apply,map_zero,zero_add,add_zero,LinearMap.sub_apply,
    mul_apply_eq_comp,connection_project,hi,map_sub]
  refine he.congr fun k => ?_
  rw [hp (connection D L M V (χ (k+1)) (j.baseChange B x))]

end UniqueCFT.Report.Arc
end
