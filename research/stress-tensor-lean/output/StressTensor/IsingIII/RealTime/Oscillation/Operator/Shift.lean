module

public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Main
import Mathlib.Tactic.Abel

/-! Translation of the Schwartz window on a fixed pair of bands.
Both the actual time group and any spatial translation commuting with
time pass through the two projections. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open QFTInfra.Foundation UniqueCFT.Diamond UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped SchwartzMap
open UniqueCFT.GNS.Spectrum
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {K : ℝ}

theorem join_translate (y : Place) (s t : ℝ) :
    Plane.join (t+s) y - s • time = Plane.join t y := by
  rw [← join_clock y (t+s), ← join_clock y t, map_add, clock,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply]
  abel

theorem time_combine (U : OneParameterUnitaryGroup E) (s t : ℝ) (x : E) :
    U.U (-t) (U.U (-s) x) = U.U (-(t+s)) x := by
  rw [← ContinuousLinearMap.comp_apply, ← U.add, neg_add]

variable (hU : PositiveSpectrum U) (i l : ℕ) (A : Place → E →L[ℂ] E)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K)

theorem operator_shift (f : 𝓢(Point 2, ℂ)) (s : ℝ) :
    operator hU i l A ha hb (f.compSubConstCLM ℂ (s • time)) =
      (U.U s).comp ((operator hU i l A ha hb f).comp (U.U (-s))) := by
  ext z
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Band.time_inner,
    operator_inner, operator_inner]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  conv_lhs => rw [← integral_add_right_eq_self _ s]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [SchwartzMap.compSubConstCLM_apply, join_translate, Band.proj_time U i (-s) x,
    Band.proj_time U l (-s) z, time_combine, time_combine]

theorem operator_time (f : 𝓢(Point 2, ℂ)) (s : ℝ) (z : E) :
    U.U s (operator hU i l A ha hb f z) =
      operator hU i l A ha hb (f.compSubConstCLM ℂ (s • time)) (U.U s z) := by
  rw [operator_shift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (U.U (-s)), ← U.add, neg_add_cancel, U.zero, one_apply_eq_self]

theorem join_space (y a : Place) (t : ℝ) :
    Plane.join t (y + a) - Plane.join 0 a = Plane.join t y := by
  funext j
  cases j using Fin.cases
  · simp
  · simp

/-- Spatial covariance transfers to the integrated cuts without any
differentiation of the position-dependent operator. -/
theorem operator_space (f : 𝓢(Point 2, ℂ)) (a : Place) (V : E →L[ℂ] E)
    (hv : Domain.PreservesTime U V) (hA : ∀ y x, V (A y x) = A (y+a) (V x)) (z : E) :
    V (operator hU i l A ha hb f z) =
      operator hU i l A ha hb (f.compSubConstCLM ℂ (Plane.join 0 a)) (V z) := by
  apply ext_inner_left ℂ
  intro x
  rw [← ContinuousLinearMap.adjoint_inner_left, operator_inner, operator_inner]
  conv_rhs => rw [← integral_add_right_eq_self _ a]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [SchwartzMap.compSubConstCLM_apply, join_space, Band.proj_commute (Band.adjoint_time hv),
    Band.proj_commute hv, ← (Band.adjoint_time hv) (-t), ← hv (-t),
    ContinuousLinearMap.adjoint_inner_left, hA]

end StressTensor.IsingIII.RealTime.Oscillation
end
