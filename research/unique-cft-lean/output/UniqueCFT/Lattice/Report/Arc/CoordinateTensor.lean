module

public import UniqueCFT.Lattice.Report.Arc.TaylorWord
public import UniqueCFT.Lattice.Report.Arc.TaylorValue

/-! Evaluating center equations in prescribed coordinates. The
coordinate tensor is formed from the images of the indeterminates,
without choosing any lifts in the local ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct
open scoped TensorProduct

variable {A E σ : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype σ] [DecidableEq σ]
    (b : Base A) (e : E ≃L[ℝ] (σ → ℝ)) (u : σ → A) {f : E → E}

def originTensor : A ⊗[ℝ] (σ → ℝ) :=
  ∑ i, u i ⊗ₜ[ℝ] Pi.single i 1

def coordinateTensor : A ⊗[ℝ] E :=
  e.symm.toContinuousLinearMap.toLinearMap.baseChange A (originTensor u)

def coordinateFunction (f : E → E) (i : σ) (x : σ → ℝ) := e (f (e.symm x)) i

def coordinateRead (i : σ) := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap

theorem origin_residue (h : ∀ i, b.residue (u i) = 0) :
    coefficient b.residue.toLinearMap (originTensor u) = 0 := by
  simp only [originTensor,map_sum,coefficient_tmul,AlgHom.toLinearMap_apply,h,zero_smul,
    Finset.sum_const_zero]

theorem coordinate_residue (h : ∀ i, b.residue (u i) = 0) :
    coefficient b.residue.toLinearMap (coordinateTensor e u) = 0 := by
  rw [coordinateTensor,coefficient_baseChange,origin_residue b u h,map_zero]

omit [DecidableEq σ] [Fintype σ] in
theorem coordinate_origin (f : E → E) (hf : f 0 = 0) (i : σ) :
    coordinateFunction e f i 0 = 0 := by
  simp [coordinateFunction,hf]

omit [DecidableEq σ] in
theorem coordinate_analytic (hf : AnalyticAt ℝ f 0) (i : σ) :
    AnalyticAt ℝ (coordinateFunction e f i) 0 := by
  have hm := hf.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt 0)
    (map_zero e.symm.toContinuousLinearMap)
  exact ((coordinateRead e i).analyticAt _).comp hm

variable [FiniteDimensional ℝ A] [CompleteSpace E]

theorem coordinate_taylor (h : ∀ i, b.residue (u i) = 0) (hf : AnalyticAt ℝ f 0)
    (l : A →ₗ[ℝ] ℝ) (i : σ) :
    e (coefficient l (taylorValue b (coordinateTensor e u) f)) i =
      l (taylor b (originTensor u) (coordinateFunction e f i)) := by
  have ha : AnalyticAt ℝ f (coefficient b.residue.toLinearMap (coordinateTensor e u)) := by
    rwa [coordinate_residue b e u h]
  refine (taylorValue_read b (coordinateTensor e u) ha l (coordinateRead e i)).trans ?_
  symm
  apply congrArg l
  have hb : AnalyticAt ℝ (coordinateRead e i ∘ f)
      (e.symm.toContinuousLinearMap (coefficient b.residue.toLinearMap (originTensor u))) := by
    rw [origin_residue b u h,map_zero]
    exact ((coordinateRead e i).analyticAt _).comp hf
  exact taylor_comp b (originTensor u) e.symm.toContinuousLinearMap hb

theorem coordinate_vanishes (h : ∀ i, b.residue (u i) = 0) (hf : AnalyticAt ℝ f 0)
    (he : ∀ i, taylor b (originTensor u) (coordinateFunction e f i) = 0) :
    taylorValue b (coordinateTensor e u) f = 0 := by
  apply coefficient_ext
  intro l
  apply e.injective
  funext i
  rw [coordinate_taylor b e u h hf l i,he,map_zero,map_zero]
  rfl

end UniqueCFT.Report.Arc
end
