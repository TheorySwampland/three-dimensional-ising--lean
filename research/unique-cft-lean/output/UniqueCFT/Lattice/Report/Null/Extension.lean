module

public import UniqueCFT.Lattice.Report.Null.Coefficient
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.TensorProduct.Finite

/-! The scalar readout of a rapidly localized observable must remain
continuous. Extend its finitely many real coordinates by Hahn–Banach
inside the prescribed layer, then extend scalars back to the algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A E H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup H] [Module ℝ H]

def ContinuousRows [TopologicalSpace H] (f : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H) : Prop :=
  ∀ (a : A) (l : A →ₗ[ℝ] ℝ), Continuous (fun x => coefficient l (f (a ⊗ₜ[ℝ] x)))

def ScalarRead (f : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H) : Prop :=
  ∀ (a : A) (l : A ⊗[ℝ] H →ₗ[ℝ] ℝ), Continuous (fun x => l (f (a ⊗ₜ[ℝ] x)))

variable [PolynormableSpace ℝ E] {N : Submodule ℝ E}

private theorem finite_extension {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Y : Submodule ℝ V) (f : N →ₗ[ℝ] V)
    (hf : ∀ l : V →ₗ[ℝ] ℝ, Continuous (fun x => l (f x))) (hy : ∀ x, f x ∈ Y) :
    ∃ g : E →ₗ[ℝ] V, (∀ l : V →ₗ[ℝ] ℝ, Continuous (fun x => l (g x))) ∧
      (∀ x, g x ∈ Y) ∧ ∀ x : N, g x = f x := by
  let e := Module.finBasis ℝ Y
  let p := f.codRestrict Y hy
  let L := fun i => (e.coord i).comp Y.subtype.leftInverse
  have he (i) (x : N) : L i (f x) = e.coord i (p x) := by
    change e.coord i (Y.subtype.leftInverse (Y.subtype (p x))) = _
    rw [LinearMap.leftInverse_apply_of_inj Y.ker_subtype]
  let F := fun i => (⟨(L i).comp f,hf (L i)⟩ : StrongDual ℝ N)
  choose G hG using fun i => StrongDual.exists_extension N (F i)
  let J := ∑ i, (G i).toLinearMap.smulRight (e i)
  have hJ (x : E) : J x = ∑ i, G i x • e i := by
    simp only [J,LinearMap.sum_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe]
  refine ⟨Y.subtype.comp J,?_,fun x => (J x).property,?_⟩
  · intro l
    simp only [LinearMap.comp_apply,hJ,map_sum,map_smul,smul_eq_mul]
    exact continuous_finsetSum _ fun i _ => (G i).continuous.mul continuous_const
  intro x
  rw [LinearMap.comp_apply,hJ]
  have hh (i) : G i x = e.repr (p x) i := (hG i x).trans (he i x)
  simp_rw [hh]
  rw [e.sum_repr]
  rfl

theorem ScalarRead.extend [FiniteDimensional ℝ A] [FiniteDimensional ℝ H]
    {B : Base A} {k : ℕ} {f : A ⊗[ℝ] ↥N →ₗ[A] A ⊗[ℝ] H}
    (hf : ScalarRead f) (hs : B.Small k f) :
    ∃ g : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H, ScalarRead g ∧ B.Small k g ∧
      ∀ x, g (N.subtype.baseChange A x) = f x := by
  let Y := (B.layer (A ⊗[ℝ] H) k).restrictScalars ℝ
  let p : N →ₗ[ℝ] A ⊗[ℝ] H := (LinearMap.liftBaseChangeEquiv A).symm f
  obtain ⟨g,hg,hy,he⟩ := finite_extension Y p (hf 1) (fun x => hs _)
  refine ⟨g.liftBaseChange A,?_,?_,?_⟩
  · intro a l
    let M : A ⊗[ℝ] H →ₗ[ℝ] A ⊗[ℝ] H := a • LinearMap.id
    exact hg (l.comp M)
  · intro x
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.liftBaseChange_tmul]
      exact (B.layer _ k).smul_mem a (hy x)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul,Submodule.subtype_apply,he]
    exact (map_smul f a ((1:A) ⊗ₜ[ℝ] x)).symm.trans
      (by rw [smul_tmul',smul_eq_mul,mul_one])
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

end UniqueCFT.Report.Null
end
