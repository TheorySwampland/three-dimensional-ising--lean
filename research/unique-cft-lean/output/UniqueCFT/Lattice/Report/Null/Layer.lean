module

public import UniqueCFT.Lattice.Report.Null.Coefficient
public import UniqueCFT.Lattice.Report.Null.Lift

/-! Detect ideal powers by real coordinate functionals on the
coefficient algebra. The space of readings need not be finite
dimensional. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Base

open TensorProduct
open scoped TensorProduct

variable {A S : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup S] [Module ℝ S]
    {B : Base A} {k : ℕ}

def annihilates (B : Base A) (k : ℕ) (l : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ a ∈ B.ideal^k, l a = 0

theorem coefficient_zero {x : A ⊗[ℝ] S} (hx : x ∈ B.layer _ k)
    {l : A →ₗ[ℝ] ℝ} (hl : B.annihilates k l) : coefficient l x = 0 := by
  rw [layer] at hx
  refine Submodule.smul_induction_on hx ?_ (fun _ _ hu hv => by rw [map_add,hu,hv,zero_add])
  intro a ha y htop
  clear htop
  induction y using TensorProduct.inductionOn with
  | tmul b s =>
    rw [smul_tmul',smul_eq_mul,coefficient_tmul,hl _ (Ideal.mul_mem_right _ _ ha),zero_smul]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,zero_add]

theorem mem_of_coefficients [FiniteDimensional ℝ A] {x : A ⊗[ℝ] S}
    (h : ∀ l, B.annihilates k l → coefficient l x = 0) :
    x ∈ B.layer _ k := by
  let U := (B.ideal ^ k).restrictScalars ℝ
  obtain ⟨V,hv⟩ := U.exists_isCompl
  let p := U.projection V hv
  have hx : x - p.rTensor S x = 0 := by
    apply coefficient_ext
    intro l
    have he : B.annihilates k (l - l.comp p) := by
      intro a ha
      rw [LinearMap.sub_apply,LinearMap.comp_apply]
      exact sub_eq_zero.mpr (congrArg l (U.projection_apply_of_mem_left hv ha).symm)
    rw [map_sub,coefficient_comp]
    refine Eq.trans ?_ (h _ he)
    clear h
    induction x using TensorProduct.inductionOn with
    | tmul a s => simp only [coefficient_tmul,LinearMap.sub_apply,sub_smul]
    | add x y hx hy =>
      rw [map_add,map_add,map_add,←hx,←hy,add_sub_add_comm]
  rw [sub_eq_zero.mp hx]
  clear hx h
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    rw [LinearMap.rTensor_tmul,tmul_eq_smul_one_tmul,layer]
    exact Submodule.smul_mem_smul (U.projection_apply_mem hv a) Submodule.mem_top
  | add x y hx hy => rw [map_add]; exact (B.layer _ k).add_mem hx hy

theorem mem_layer_iff [FiniteDimensional ℝ A] (B : Base A) (k : ℕ) (x : A ⊗[ℝ] S) :
    x ∈ B.layer _ k ↔ ∀ l, B.annihilates k l → coefficient l x = 0 :=
  ⟨fun hx _ => coefficient_zero hx,mem_of_coefficients⟩

theorem range_lift_real [FiniteDimensional ℝ A]
    {N : Submodule ℝ S} {Nq : Submodule A (A ⊗[ℝ] S)}
    {σ : A ⊗[ℝ] ↥N →ₗ[A] A ⊗[ℝ] S}
    (hσ : B.Small 1 (σ - N.subtype.baseChange A)) (hN : ∀ y, σ y ∈ Nq)
    (h : ∀ k x, x ∈ Nq → x ∈ B.layer _ k →
      ∀ l, B.annihilates (k+1) l → coefficient l x ∈ N) :
    Nq = LinearMap.range σ := by
  obtain ⟨V,hV⟩ := N.exists_isCompl
  refine range_lift_projection hσ hN ((N.projectionOnto V hV).baseChange A) ?_
  intro k x hx hk
  refine mem_of_coefficients fun l hl => ?_
  rw [map_sub,coefficient_baseChange,coefficient_baseChange,sub_eq_zero]
  exact (N.projection_apply_of_mem_left hV (h k x hx hk l hl)).symm

end UniqueCFT.Report.Null.Base
end
