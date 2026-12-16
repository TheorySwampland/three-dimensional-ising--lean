module

public import UniqueCFT.Lattice.Report.Arc.TaylorIdentity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Nondegeneracy of the deformed pairing. Its Gram operator in a
real orthonormal basis is the identity modulo the augmentation
ideal, so the difference from the identity is nilpotent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct RealInnerProductSpace

variable {A V : Type} [CommRing A] [Algebra ℝ A] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def gram (H : (A ⊗[ℝ] V) →ₗ[A] (A ⊗[ℝ] V) →ₗ[A] A) :
    Module.End A (A ⊗[ℝ] V) where
  toFun x := ∑ i, H x (1 ⊗ₜ[ℝ] stdOrthonormalBasis ℝ V i) ⊗ₜ[ℝ] stdOrthonormalBasis ℝ V i
  map_add' := by
    intros
    simp only [map_add,LinearMap.add_apply,add_tmul,Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [RingHom.id_apply,map_smul,LinearMap.smul_apply,Finset.smul_sum,smul_tmul']

variable (b : Base A) (H : (A ⊗[ℝ] V) →ₗ[A] (A ⊗[ℝ] V) →ₗ[A] A)
    (hr : ∀ x y, b.residue (H x y) =
      ⟪coefficient b.residue.toLinearMap x,coefficient b.residue.toLinearMap y⟫)

include hr in
private theorem gram_residue (x : A ⊗[ℝ] V) :
    coefficient b.residue.toLinearMap (gram H x) = coefficient b.residue.toLinearMap x := by
  simp only [gram,LinearMap.coe_mk,AddHom.coe_mk,map_sum,coefficient_tmul,
    AlgHom.toLinearMap_apply,hr,map_one,one_smul]
  simp_rw [← real_inner_comm (coefficient b.residue.toLinearMap x)]
  exact (stdOrthonormalBasis ℝ V).sum_repr' _

include hr in
theorem gram_separate (x y : A ⊗[ℝ] V) (he : ∀ u, H x u = H y u) : x = y := by
  have hs : b.Small 1 (1 - gram H) := by
    intro z
    have hz := Arc.residue_layer b (z - gram H z)
    rw [map_sub,gram_residue b H hr,sub_self,tmul_zero,sub_zero] at hz
    exact hz
  have hv : gram H x = gram H y := by
    simp only [gram,LinearMap.coe_mk,AddHom.coe_mk,he]
  have hl (n : ℕ) : x-y ∈ b.layer _ n := by
    induction n with
    | zero => rw [Base.layer_zero]; exact Submodule.mem_top
    | succ n ih =>
      have ht := hs.push ih
      rwa [LinearMap.sub_apply,one_apply_eq_self,map_sub,hv,sub_self,sub_zero] at ht
  exact sub_eq_zero.mp (by simpa only [Base.layer_order,Submodule.mem_bot] using hl b.order)

end UniqueCFT.Report.Null
end
