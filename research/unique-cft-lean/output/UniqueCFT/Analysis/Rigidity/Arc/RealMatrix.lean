module

public import UniqueCFT.Analysis.Rigidity.Arc.Relative
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The row index of the weight matrix is the testing direction.
Taking its real part on the real slice commutes with evaluating the
skew product with the real Jacobian. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Module

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]

def realMatrix (b : Basis ι ℝ E) (A : ι → ι → ℂ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, (A i j).re •
    (b.coord j).toContinuousLinearMap.smulRight (b.coord i).toContinuousLinearMap

theorem realMatrix_test (b : Basis ι ℝ E) (A : ι → ι → ℂ) (u : E) (i : ι) :
    realMatrix b A u (b i) = ∑ j, (A i j).re * b.repr u j := by
  classical
  simp only [realMatrix,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap',Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul]
  simp

theorem realMatrix_entry (b : Basis ι ℝ E) (A : ι → ι → ℂ) (j i : ι) :
    realMatrix b A (b j) (b i) = (A i j).re := by
  classical
  simp [realMatrix_test,Finsupp.single_apply]

theorem realMatrix_eq (b : Basis ι ℝ E) (A : ι → ι → ℂ)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (ha : ∀ i j, (A i j).re = B (b j) (b i)) :
    realMatrix b A = B := by
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro j
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  exact (realMatrix_entry b A j i).trans (ha i j)

omit [FiniteDimensional ℝ E] in
private theorem smooth_multiple {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {h : E → ℝ} (hh : ContDiffAt ℝ 1 h 0) (y : Y) :
    ContDiffAt ℝ 1 (fun x => h x • y) 0 :=
  hh.smul_const y

theorem realMatrix_smooth (b : Basis ι ℝ E) {A : ι → ι → E → ℂ}
    (ha : ∀ i j, ContDiffAt ℝ 1 (A i j) 0) :
    ContDiffAt ℝ 1 (fun x => realMatrix b (fun i j => A i j x)) 0 := by
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hr : ContDiffAt ℝ 1 (fun x => (A i j x).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp _ (ha i j)
  exact smooth_multiple (Y := E →L[ℝ] E →L[ℝ] ℝ) hr
    ((b.coord j).toContinuousLinearMap.smulRight (b.coord i).toContinuousLinearMap)

def productEntry {R : Type*} [CommRing R] (A D : ι → ι → R) (i j : ι) : R :=
  ∑ k, A i k * D k j

def skewEntry {R : Type*} [CommRing R] (A D : ι → ι → R) (i j : ι) : R :=
  productEntry A D i j - productEntry A D j i

def jacobian (b : Basis ι ℝ E) (F : E → E) (x : E) (i j : ι) : ℂ :=
  (b.repr (fderiv ℝ F x (b j)) i : ℂ)

theorem productEntry_re (b : Basis ι ℝ E) (A : ι → ι → ℂ)
    (F : E → E) (x : E) (i j : ι) :
    (productEntry A (jacobian b F x) i j).re =
      realMatrix b A (fderiv ℝ F x (b j)) (b i) := by
  simp [productEntry,jacobian,realMatrix_test,Complex.re_sum,Complex.mul_re]

theorem skewEntry_re (b : Basis ι ℝ E) (A : ι → ι → E → ℂ)
    (F : E → E) (x : E) (i j : ι) :
    (skewEntry (fun i j => A i j x) (jacobian b F x) i j).re =
      skew (fun y => realMatrix b (fun i j => A i j y)) F x (b j) (b i) := by
  rw [skewEntry,Complex.sub_re,productEntry_re,productEntry_re,skew_apply]

end UniqueCFT.Rigidity.Arc
end
