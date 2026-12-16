module

public import UniqueCFT.Lattice.Report.Arc.CoordinateTensor
public import UniqueCFT.Lattice.Report.Arc.TaylorMap
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Entries of the scalar-extended Jacobian in the same coordinates
as the center equations. The test direction is the preimage of a
coordinate unit vector, with the row applied after differentiation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct

variable {A E σ : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype σ] [DecidableEq σ]
    (b : Base A) (e : E ≃L[ℝ] (σ → ℝ)) (u : σ → A) {f : E → E}

def basisAt (j : σ) := e.symm (Pi.single j 1)

def coordinateJacobian (f : E → E) (i j : σ) (x : σ → ℝ) :=
  e (fderiv ℝ f (e.symm x) (basisAt e j)) i

omit [Fintype σ] in
theorem tangent_analytic (hf : AnalyticAt ℝ f 0) (i j : σ) :
    AnalyticAt ℝ (fun y => e (fderiv ℝ f y (basisAt e j)) i) 0 := by
  let H := ContinuousLinearMap.apply ℝ E (basisAt e j)
  exact ((coordinateRead e i).analyticAt _).comp ((H.analyticAt _).comp hf.fderiv)

theorem jacobian_analytic (hf : AnalyticAt ℝ f 0) (i j : σ) :
    AnalyticAt ℝ (coordinateJacobian e f i j) 0 :=
  (tangent_analytic e hf i j).comp_of_eq (e.symm.toContinuousLinearMap.analyticAt 0)
    (map_zero e.symm.toContinuousLinearMap)

theorem coordinate_taylorMap (h : ∀ i, b.residue (u i) = 0) (hf : AnalyticAt ℝ f 0)
    (l : A →ₗ[ℝ] ℝ) (i j : σ) :
    e (coefficient l (taylorMap b (coordinateTensor e u) f (1 ⊗ₜ[ℝ] basisAt e j))) i =
      l (taylor b (originTensor u) (coordinateJacobian e f i j)) := by
  have ha : AnalyticAt ℝ f (coefficient b.residue.toLinearMap (coordinateTensor e u)) := by
    rwa [coordinate_residue b e u h]
  refine (taylorMap_read b (coordinateTensor e u) f ha l (coordinateRead e i) (basisAt e j)).trans ?_
  symm
  apply congrArg l
  have hb : AnalyticAt ℝ (fun y => e (fderiv ℝ f y (basisAt e j)) i)
      (e.symm.toContinuousLinearMap (coefficient b.residue.toLinearMap (originTensor u))) := by
    rw [origin_residue b u h,map_zero]
    exact tangent_analytic e hf i j
  exact taylor_comp b (originTensor u) e.symm.toContinuousLinearMap hb

end UniqueCFT.Report.Arc
end
