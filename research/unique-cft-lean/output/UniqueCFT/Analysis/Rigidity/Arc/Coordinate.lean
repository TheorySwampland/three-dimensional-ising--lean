module

public import UniqueCFT.Analysis.Rigidity.Arc.Realization
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Analytic.Constructions

/-! The residual and its Jacobian columns in a fixed real basis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Module Filter
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : Basis ι ℝ E)

def residual (F : E → E) (i : ι) (y : ι → ℝ) : ℝ := b.repr (F (b.equivFunL.symm y)) i

def column (F : E → E) (i j : ι) (y : ι → ℝ) : ℝ :=
  b.repr (fderiv ℝ F (b.equivFunL.symm y) (b j)) i

variable {F : E → E}

theorem analytic_residual (h : AnalyticAt ℝ F 0) (i : ι) :
    AnalyticAt ℝ (residual b F i) 0 := by
  have hu : AnalyticAt ℝ (F ∘ b.equivFunL.symm) 0 :=
    (show AnalyticAt ℝ F (b.equivFunL.symm 0) by simpa using h).comp
      (b.equivFunL.symm.toContinuousLinearMap.analyticAt _)
  exact ((b.coord i).toContinuousLinearMap.analyticAt _).comp hu

theorem analytic_column (h : AnalyticAt ℝ F 0) (i j : ι) :
    AnalyticAt ℝ (column b F i j) 0 := by
  let := FiniteDimensional.completeSpace ℝ E
  have hu : AnalyticAt ℝ (fderiv ℝ F ∘ b.equivFunL.symm) 0 :=
    (show AnalyticAt ℝ (fderiv ℝ F) (b.equivFunL.symm 0) by simpa using h.fderiv).comp
      (b.equivFunL.symm.toContinuousLinearMap.analyticAt _)
  exact ((b.coord i).toContinuousLinearMap.analyticAt _).comp
    (((ContinuousLinearMap.apply ℝ E (b j)).analyticAt _).comp hu)

theorem column_eq [DecidableEq ι] (h : AnalyticAt ℝ F 0) (i j : ι) :
    column b F i j =ᶠ[𝓝 0]
      fun y => fderiv ℝ (residual b F i) y (Pi.single j 1) := by
  have ht : Tendsto b.equivFunL.symm (𝓝 0) (𝓝 0) := by
    simpa using b.equivFunL.symm.continuous.tendsto 0
  filter_upwards [ht.eventually h.eventually_analyticAt] with y hy
  have hd := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp y
    (hy.differentiableAt.hasFDerivAt.comp y b.equivFunL.symm.toContinuousLinearMap.hasFDerivAt)
  have he : b.equivFunL.symm (Pi.single j 1) = b j := by
    apply b.equivFunL.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext i
    simp [Basis.equivFunL_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]
  change _ = fderiv ℝ ((b.coord i).toContinuousLinearMap ∘ (F ∘ b.equivFunL.symm)) y _
  rw [hd.fderiv]
  change _ = b.repr (fderiv ℝ F (b.equivFunL.symm y) (b.equivFunL.symm (Pi.single j 1))) i
  rw [he]
  rfl

end UniqueCFT.Rigidity.Arc
end
