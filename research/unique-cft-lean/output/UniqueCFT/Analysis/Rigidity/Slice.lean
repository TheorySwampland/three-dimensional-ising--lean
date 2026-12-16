module

public import UniqueCFT.Analysis.Rigidity.Drift
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! The finite-dimensional slice solves the transverse fixed point
equation exactly. When the block map is analytic, its reduced
equation is analytic as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E → E} {q : E} (M : Germ T q)

def lift (z : M.Base) := M.chart z

theorem lift_zero : M.lift 0 = q := M.chart_zero

omit [CompleteSpace E] in
theorem center_base (z : M.Base) : M.split.center z = z := by
  obtain ⟨x,hx⟩ := z.property
  change M.split.center x = (z:E) at hx
  rw [← hx,M.split.center_id]

theorem lift_derivative : HasStrictFDerivAt M.lift M.Base.subtypeL 0 := by
  have h := M.chart_derivative.comp 0 M.Base.subtypeL.hasStrictFDerivAt
  have he : (M.linear.symm : E →L[ℝ] E).comp M.Base.subtypeL = M.Base.subtypeL := by
    ext z
    change M.linear.symm z = (z:E)
    apply M.linear.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,M.linear_apply,M.center_base]
    have hf := M.split.fixed z
    rw [M.center_base] at hf
    rw [hf,sub_self,sub_zero]
  rw [he] at h
  exact h

theorem lift_identity :
    ∀ᶠ z in 𝓝 (0 : M.Base), M.coordinate (M.lift z) = z ∧
      T (M.lift z) - M.lift z = ↑(M.drift z) := by
  have ht : Tendsto M.Base.subtypeL (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using M.Base.subtypeL.continuous.tendsto 0
  filter_upwards [ht.eventually M.change_chart] with z hz
  change M.split.center (M.lift z - q) -
    ((T (M.lift z) - M.lift z) - M.split.center (T (M.lift z) - M.lift z)) = (z:E) at hz
  have he := congrArg M.split.center hz
  rw [map_sub,M.split.center_id,map_sub M.split.center (T (M.lift z) - M.lift z),
    M.split.center_id,M.center_base,sub_self,sub_zero] at he
  refine ⟨Subtype.ext he,?_⟩
  rw [he,sub_eq_self] at hz
  exact sub_eq_zero.mp hz

omit [CompleteSpace E] in
theorem analytic_change (h : AnalyticAt ℝ T q) : AnalyticAt ℝ M.change q := by
  have hs : AnalyticAt ℝ (fun y : E => y-q) q := analyticAt_id.sub analyticAt_const
  have hd := h.sub analyticAt_id
  exact ((M.split.center.analyticAt _).comp hs).sub
    (hd.sub ((M.split.center.analyticAt _).comp hd))

theorem analytic_chart (h : AnalyticAt ℝ T q) : AnalyticAt ℝ M.chart 0 := by
  have hc := M.change_derivative
  have ha := (hc.toOpenPartialHomeomorph M.change).analyticAt_symm'
    hc.mem_toOpenPartialHomeomorph_source (M.analytic_change h)
    (i := M.linear) hc.hasFDerivAt.fderiv
  change AnalyticAt ℝ M.chart (M.change q) at ha
  rwa [M.change_zero] at ha

theorem analytic_lift (h : AnalyticAt ℝ T q) : AnalyticAt ℝ M.lift 0 :=
  (M.analytic_chart h).comp_of_eq (M.Base.subtypeL.analyticAt _) rfl

theorem analytic_drift (h : AnalyticAt ℝ T q) : AnalyticAt ℝ M.drift 0 := by
  have hl := M.analytic_lift h
  exact (M.project.analyticAt _).comp ((h.comp_of_eq hl M.lift_zero).sub hl)

end UniqueCFT.Rigidity.Germ
end
