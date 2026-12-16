module

public import UniqueCFT.Lattice.Report.Null.Scalar
public import UniqueCFT.Lattice.Report.Arc.Operator
public import UniqueCFT.Lattice.Report.Arc.Exponential

/-! Changing the finite local algebra preserves the moving invisible
subspace and all the marked equations. The new module is generated
by pure tensors with real vectors, even when the scalar homomorphism
is not surjective. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A B E H N : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup N] [Module ℝ N]
    {b : Base A} {Z : Mode ℝ E N H} (Q : System b (Z.scalar A))
    (D : Arc.Differential A B) (c : Base B)

theorem lower_layer {x : A ⊗[ℝ] E} (hx : x ∈ b.layer _ 1) :
    D.project.toLinearMap.rTensor E x ∈ c.layer _ 1 := by
  rw [Base.layer,pow_one] at hx ⊢
  refine Submodule.smul_induction_on hx ?_ (fun _ _ hu hv => by
    rw [map_add]; exact Submodule.add_mem _ hu hv)
  intro a ha y _
  rw [D.project_smul]
  exact Submodule.smul_mem_smul ((Arc.residue_project b c D.project a).trans ha)
    Submodule.mem_top

theorem lower_small {F : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H} {f : E →ₗ[ℝ] H}
    (h : b.Small 1 (F - f.baseChange A)) :
    c.Small 1 (D.lowerMap F - f.baseChange B) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    have ht := lower_layer D c (h (1 ⊗ₜ[ℝ] x))
    rw [LinearMap.sub_apply,LinearMap.baseChange_tmul,map_sub,LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply,map_one] at ht
    rw [LinearMap.sub_apply,D.lowerMap_tmul,LinearMap.baseChange_tmul]
    simpa only [smul_sub,smul_tmul',smul_eq_mul,mul_one] using (c.layer _ 1).smul_mem a ht
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem lower_eigen {F : Module.End A (A ⊗[ℝ] E)} {r : ℝ}
    (h : b.Small 1 (F - algebraMap ℝ A r • LinearMap.id)) :
    c.Small 1 (D.lowerMap F - algebraMap ℝ B r • LinearMap.id) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    have ht := lower_layer D c (h (1 ⊗ₜ[ℝ] x))
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,D.project_smul,
      AlgHom.commutes,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one] at ht
    rw [LinearMap.sub_apply,D.lowerMap_tmul,LinearMap.smul_apply,LinearMap.id_apply]
    have he := (c.layer _ 1).smul_mem a ht
    rwa [smul_sub,smul_comm a (algebraMap ℝ B r),smul_tmul',smul_eq_mul,mul_one] at he
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

def System.lower : System c (Z.scalar B) where
  R := D.lowerMap Q.R
  σ := D.lowerMap Q.σ
  near := lower_small D c Q.near
  lift := lower_small D c Q.lift
  invariant x := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      obtain ⟨v,hv⟩ := Q.invariant (1 ⊗ₜ[ℝ] x)
      exact ⟨a • D.project.toLinearMap.rTensor N v, by
        rw [map_smul,←D.lower_apply,hv,D.lowerMap_tmul,map_smul,←D.lower_apply]⟩
    | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy

variable {Q}

def Marker.lower (m : Marker Q) (D : Arc.Differential A B) (c : Base B) :
    Marker (Q.lower D c) where
  L := D.lowerMap m.L
  C := D.lowerMap m.C
  Lbase := lower_small D c m.Lbase
  Cbase := lower_eigen D c m.Cbase
  Lσ x := by
    change D.lowerMap m.L (D.lowerMap Q.σ x) = 0
    induction x using TensorProduct.inductionOn with
    | tmul a x => rw [D.lowerMap_tmul,map_smul,←D.lower_apply,m.Lσ,map_zero,smul_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  LR x := by
    have he : m.L.comp Q.R = m.C.comp m.L := LinearMap.ext m.LR
    exact DFunLike.congr_fun ((D.lower_comp m.L Q.R).symm.trans
      ((congrArg D.lowerMap he).trans (D.lower_comp m.C m.L))) x
  M := D.lowerMap m.M
  Mbase := lower_small D c m.Mbase
  LM x := by
    have he : m.L.comp m.M = LinearMap.id := LinearMap.ext m.LM
    exact DFunLike.congr_fun ((D.lower_comp m.L m.M).symm.trans
      ((congrArg D.lowerMap he).trans D.lower_id)) x
  RM x := by
    change D.lowerMap Q.R (D.lowerMap m.M x) - D.lowerMap m.M (D.lowerMap m.C x) ∈
      LinearMap.range (D.lowerMap Q.σ)
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      obtain ⟨v,hv⟩ := m.RM (1 ⊗ₜ[ℝ] x)
      refine ⟨a • D.project.toLinearMap.rTensor N v,?_⟩
      rw [map_smul,←D.lower_apply,hv,map_sub,smul_sub,D.lowerMap_tmul,D.lowerMap_tmul,
        map_smul,map_smul,←D.lower_apply,←D.lower_apply]
    | add x y hx hy =>
      simp only [map_add,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy

end UniqueCFT.Report.Null
end
