module

public import UniqueCFT.Lattice.Report.Arc.Operator
public import UniqueCFT.Lattice.Report.Null.Continuous

/-! Constant linear maps and the normalization of a readout are
preserved when the coefficient algebra changes. Continuity is tested
using the real scalar coordinates of the original readout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A B E H N : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup N] [Module ℝ N] (D : Arc.Differential A B)

theorem lower_baseChange (f : E →ₗ[ℝ] H) :
    D.lowerMap (f.baseChange A) = f.baseChange B := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [D.lowerMap_tmul,LinearMap.baseChange_tmul,LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply,map_one,smul_tmul',smul_eq_mul,mul_one]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem dot_baseChange (f : E →ₗ[ℝ] H) :
    D.dotMap (f.baseChange A) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [D.dotMap_tmul,LinearMap.baseChange_tmul,LinearMap.rTensor_tmul,
      D.dot_one,zero_tmul,smul_zero,LinearMap.zero_apply]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem ScalarRead.lower [TopologicalSpace E] {L : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H}
    (h : ScalarRead L) : ScalarRead (D.lowerMap L) := by
  intro z l
  let T : Module.End ℝ (B ⊗[ℝ] H) := z • LinearMap.id
  exact h 1 (l.comp (T.comp (D.project.toLinearMap.rTensor H)))

theorem Marker.normalized_lower {b : Base A} {Z : Mode ℝ E N H}
    {Q : System b (Z.scalar A)} {m : Marker Q}
    (hm : ∀ y, m.L ((Z.scalar A).U y) = y) :
    ∀ y, D.lowerMap m.L ((Z.scalar B).U y) = y := by
  have he : m.L.comp (Z.U.baseChange A) = LinearMap.id := LinearMap.ext hm
  have ht := congrArg D.lowerMap he
  rw [D.lower_comp,lower_baseChange,D.lower_id] at ht
  exact LinearMap.congr_fun ht

end UniqueCFT.Report.Null
end
