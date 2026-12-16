module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Differentiation of the pairing between an observable and a
moving functional, with the ordinary maximum norm on the product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {x : E}

theorem pair_analytic (hf : AnalyticAt ℝ f x) (a : E →L[ℝ] ℝ) :
    AnalyticAt ℝ (fun z : E × (E →L[ℝ] ℝ) => z.2 (f z.1)) (x,a) := by
  have h : AnalyticAt ℝ (fun z : E × (E →L[ℝ] ℝ) => f z.1) (x,a) :=
    hf.comp analyticAt_fst
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).analyticAt_bilinear (a,f x)).comp₂
    analyticAt_snd h

theorem pair_derivative (hf : DifferentiableAt ℝ f x) (a : E →L[ℝ] ℝ) :
    ‖fderiv ℝ (fun z : E × (E →L[ℝ] ℝ) => z.2 (f z.1)) (x,a)‖ ≤
      ‖f x‖ + ‖a.comp (fderiv ℝ f x)‖ := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,a))).clm_apply
    (hf.hasFDerivAt.comp (x,a) hasFDerivAt_fst)
  refine le_trans (congrArg norm h.fderiv).le ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  change ‖(a.comp (fderiv ℝ f x)) z.1 + z.2 (f x)‖ ≤ _
  rw [add_mul,add_comm (‖f x‖ * ‖z‖)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((a.comp (fderiv ℝ f x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))
  rw [mul_comm ‖f x‖]
  exact (z.2.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_snd_le z) (norm_nonneg _))

end UniqueCFT.Rigidity.Chain
end
