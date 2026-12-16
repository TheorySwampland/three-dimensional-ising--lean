module

public import UniqueCFT.Lattice.Report.Null.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Projection

/-! Extract real components of a reading with values in a finite
algebra. A component commutes with the scalar extension of every
real linear operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A]
    {S T : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]

def coefficient (l : A →ₗ[ℝ] ℝ) : A ⊗[ℝ] S →ₗ[ℝ] S :=
  (TensorProduct.lid ℝ S).toLinearMap.comp (l.rTensor S)

@[simp] theorem coefficient_tmul (l : A →ₗ[ℝ] ℝ) (a : A) (s : S) :
    coefficient l (a ⊗ₜ[ℝ] s) = l a • s := by
  simp [coefficient]

theorem coefficient_baseChange (l : A →ₗ[ℝ] ℝ) (f : S →ₗ[ℝ] T) (x : A ⊗[ℝ] S) :
    coefficient l (f.baseChange A x) = f (coefficient l x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a s => simp
  | add x y hx hy => simp only [map_add,hx,hy]

theorem coefficient_comp (l : A →ₗ[ℝ] ℝ) (f : A →ₗ[ℝ] A) (x : A ⊗[ℝ] S) :
    coefficient l (f.rTensor S x) = coefficient (l.comp f) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a s => simp
  | add x y hx hy => simp only [map_add,hx,hy]

theorem reassemble {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ A) (x : A ⊗[ℝ] S) :
    (∑ i, b i ⊗ₜ[ℝ] coefficient (b.coord i) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    simp only [coefficient_tmul,←smul_tmul,←sum_tmul]
    exact congrArg (fun z => z ⊗ₜ[ℝ] s) (b.sum_repr a)
  | add x y hx hy => simp only [map_add,tmul_add,Finset.sum_add_distrib,hx,hy]

theorem coefficient_ext [FiniteDimensional ℝ A] (x : A ⊗[ℝ] S)
    (h : ∀ l : A →ₗ[ℝ] ℝ, coefficient l x = 0) : x = 0 := by
  let b := Module.finBasis ℝ A
  exact (reassemble b x).symm.trans (by simp only [h,tmul_zero,Finset.sum_const_zero])

end UniqueCFT.Report.Null
end
