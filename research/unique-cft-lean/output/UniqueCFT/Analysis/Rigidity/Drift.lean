module

public import UniqueCFT.Analysis.Rigidity.Coordinate
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel

/-! Reduction of the true one-step displacement to its
finite-dimensional center component. The error is bounded by an
arbitrarily small multiple of the *transverse residual*, without
estimating any distance to the set of fixed points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Scaling Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem small_diff {f : E → F} {x : E} (hf : HasStrictFDerivAt f (0 : E →L[ℝ] F) x)
    {Z : Type*} {l : Filter Z} {u v : Z → E}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in l, ‖f (u t) - f (v t)‖ ≤ ε * ‖u t - v t‖ := by
  filter_upwards [(hu.prodMk_nhds hv).eventually (hf.isLittleO.def he)] with t h
  simpa only [zero_apply,sub_zero] using h

namespace Germ

variable {T : E → E} {q : E} (M : Germ T q)

abbrev Base := M.split.center.range

abbrev project : E →L[ℝ] M.Base := M.split.center.rangeRestrict

def coordinate (y : E) : M.Base := M.project (y-q)

def component (y : E) : M.Base := M.project (T y-y)

theorem component_diff (y : E) :
    M.coordinate (T y) - M.coordinate y = M.component y := by
  rw [coordinate,coordinate,← map_sub,sub_sub_sub_cancel_right,component]

theorem coordinate_limit : Tendsto M.coordinate (𝓝 q) (𝓝 0) := by
  change Tendsto (fun y => M.project (y-q)) (𝓝 q) (𝓝 0)
  simpa only [Function.comp_def,id_eq,sub_self,map_zero] using
    M.project.continuous.continuousAt.tendsto.comp
      ((tendsto_id : Tendsto (fun y : E => y) (𝓝 q) (𝓝 q)).sub_const q)

theorem component_derivative :
    HasStrictFDerivAt M.component (0 : E →L[ℝ] M.Base) q := by
  have h := M.project.hasStrictFDerivAt.comp q
    (M.derivative.sub (hasStrictFDerivAt_id (𝕜 := ℝ) q))
  have he : M.project.comp (M.A - ContinuousLinearMap.id ℝ E) = 0 := by
    ext x
    change M.split.center (M.A x - x) = 0
    rw [map_sub,M.split.center_comm,M.split.fixed,sub_self]
  rw [he] at h
  exact h

theorem change_residual (y : E) :
    M.change y - ↑(M.coordinate y) = -(M.split.stable (T y-y) + M.split.unstable (T y-y)) := by
  change M.split.center (y-q) - ((T y-y) - M.split.center (T y-y)) -
    M.split.center (y-q) = _
  have he : (T y-y) - M.split.center (T y-y) =
      M.split.stable (T y-y) + M.split.unstable (T y-y) := by
    rw [sub_eq_iff_eq_add,add_right_comm,M.split.sum]
  rw [he]
  abel

variable [CompleteSpace E]

def reduced (z : E) := M.component (M.chart z)

def drift (z : M.Base) := M.reduced z

theorem reduced_derivative :
    HasStrictFDerivAt M.reduced (0 : E →L[ℝ] M.Base) 0 := by
  have hc : HasStrictFDerivAt M.component (0 : E →L[ℝ] M.Base) (M.chart 0) :=
    M.chart_zero.symm ▸ M.component_derivative
  have h := hc.comp 0 M.chart_derivative
  rw [ContinuousLinearMap.zero_comp] at h
  exact h

theorem drift_derivative :
    HasStrictFDerivAt M.drift (0 : M.Base →L[ℝ] M.Base) 0 := by
  have h := M.reduced_derivative.comp 0 M.Base.subtypeL.hasStrictFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h
  exact h

theorem drift_zero : M.drift 0 = 0 := by
  change M.component (M.chart 0) = 0
  rw [M.chart_zero,component,M.fixed,sub_self,map_zero]

theorem drift_limit : Tendsto (fun y => M.drift (M.coordinate y)) (𝓝 q) (𝓝 0) := by
  simpa only [Function.comp_def,M.drift_zero] using M.drift_derivative.continuousAt.tendsto.comp M.coordinate_limit

theorem drift_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 q, ‖M.component y - M.drift (M.coordinate y)‖ ≤
      ε * (‖M.split.stable (T y-y)‖ + ‖M.split.unstable (T y-y)‖) := by
  have h₁ : Tendsto M.change (𝓝 q) (𝓝 0) := by
    simpa only [M.change_zero] using M.change_derivative.continuousAt.tendsto
  have h₂ : Tendsto (fun y => (M.coordinate y : E)) (𝓝 q) (𝓝 0) :=
    M.Base.subtypeL.continuous.continuousAt.tendsto.comp M.coordinate_limit
  filter_upwards [small_diff M.reduced_derivative h₁ h₂ he,M.chart_change] with y h hy
  rw [M.change_residual,norm_neg] at h
  unfold reduced at h
  rw [hy] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) he.le)

end Germ
end UniqueCFT.Rigidity
end
