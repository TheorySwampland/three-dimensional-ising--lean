module

public import UniqueCFT.Conformal.Domain.TraceFrame
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One continuous Schwartz seminorm dominates every time derivative
through order N on every spatial slice. The two integrable factors use
the actual one-dimensional time and two-dimensional spatial volumes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open QFTInfra.Foundation UniqueCFT.Diamond UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped SchwartzMap

theorem pack_volume : MeasurePreserving Plane.pack :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _).comp
    Measure.measurePreserving_swap

theorem pack_apply (y : Place) (t : ℝ) : Plane.pack (y,t) = Plane.join t y := rfl

theorem time_unit : ‖time‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    fin_cases i <;> norm_num [time]
  simpa using norm_le_pi_norm time 0

def clock : ℝ →L[ℝ] Point 2 := ContinuousLinearMap.toSpanSingleton ℝ time

theorem norm_clock : ‖clock‖ = 1 := by
  rw [clock, ContinuousLinearMap.norm_toSpanSingleton, time_unit]

theorem join_clock (y : Place) (t : ℝ) : Plane.join 0 y + clock t = Plane.join t y := by
  simpa only [Plane.join_zero, Plane.foot_join, sub_zero, clock,
    ContinuousLinearMap.toSpanSingleton_apply] using Plane.join_shift t (Plane.join 0 y)

theorem time_le (y : Place) (t : ℝ) : ‖t‖ ≤ ‖Plane.join t y‖ := by
  simpa only [Plane.join_zero] using norm_le_pi_norm (Plane.join t y) 0

theorem space_le (y : Place) (t : ℝ) : ‖y‖ ≤ ‖Plane.join t y‖ := by
  simpa only [Plane.foot_join] using Plane.foot_le (Plane.join t y)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem slice_smooth (f : 𝓢(Point 2, F)) (y : Place) :
    ContDiff ℝ ∞ (fun t => f (Plane.join t y)) := by
  rw [show (fun t => f (Plane.join t y)) = (fun t => f (Plane.join 0 y + clock t)) from
    funext fun t => congrArg f (join_clock y t).symm]
  exact (f.smooth ⊤).comp (contDiff_const.add clock.contDiff)

theorem slice_deriv (f : 𝓢(Point 2, F)) (y : Place) (k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k (fun s => f (Plane.join s y)) t‖ ≤
      ‖iteratedFDeriv ℝ k f (Plane.join t y)‖ := by
  let g (x : Point 2) := f (Plane.join 0 y + x)
  have hg : ContDiff ℝ ∞ g := (f.smooth ⊤).comp (contDiff_const.add contDiff_id)
  have he : (fun s => f (Plane.join s y)) = g ∘ clock :=
    funext fun s => congrArg f (join_clock y s).symm
  rw [he, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    clock.iteratedFDeriv_comp_right hg t (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp only [g, iteratedFDeriv_comp_add_left, join_clock, norm_clock, Finset.prod_const_one, mul_one]

def testSize (N : ℕ) : Seminorm ℝ 𝓢(Point 2, F) :=
  (Finset.Iic (5, N)).sup (schwartzSeminormFamily ℝ (Point 2) F)

theorem continuous_testSize (N : ℕ) : Continuous (testSize (F := F) N) :=
  (schwartz_withSeminorms ℝ (Point 2) F).continuous_finsetSup_seminorm _

theorem testSize_nonneg (N : ℕ) (f : 𝓢(Point 2, F)) : 0 ≤ testSize N f :=
  apply_nonneg _ _

def timeWeight (t : ℝ) := ((1 + ‖t‖) ^ 2)⁻¹

def spaceWeight (y : Place) := ((1 + ‖y‖) ^ 3)⁻¹

theorem timeWeight_pos (t : ℝ) : 0 < timeWeight t := by unfold timeWeight; positivity

theorem spaceWeight_pos (y : Place) : 0 < spaceWeight y := by unfold spaceWeight; positivity

theorem integrable_timeWeight : Integrable timeWeight := by
  have h : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-((2 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine h.congr (Eventually.of_forall fun t => ?_)
  change (1 + ‖t‖) ^ (-((2 : ℕ) : ℝ)) = _
  rw [timeWeight, Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem integrable_spaceWeight : Integrable spaceWeight := by
  have h : Integrable (fun y : Place => (1 + ‖y‖) ^ (-((3 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by norm_num [Place])
  refine h.congr (Eventually.of_forall fun y => ?_)
  change (1 + ‖y‖) ^ (-((3 : ℕ) : ℝ)) = _
  rw [spaceWeight, Real.rpow_neg (by positivity), Real.rpow_natCast]

def majorant (N : ℕ) (f : 𝓢(Point 2, F)) (y : Place) (t : ℝ) :=
  (2 ^ 5 * testSize N f) * spaceWeight y * timeWeight t

theorem majorant_nonneg (N : ℕ) (f : 𝓢(Point 2, F)) (y : Place) (t : ℝ) :
    0 ≤ majorant N f y t :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (testSize_nonneg N f))
    (spaceWeight_pos y).le) (timeWeight_pos t).le

theorem integrable_majorant (N : ℕ) (f : 𝓢(Point 2, F)) (y : Place) :
    Integrable (majorant N f y) := integrable_timeWeight.const_mul _

theorem integrable_majorant_prod (N : ℕ) (f : 𝓢(Point 2, F)) :
    Integrable (fun z : Place × ℝ => majorant N f z.1 z.2) :=
  (integrable_spaceWeight.const_mul _).mul_prod integrable_timeWeight

theorem integrable_majorant_outer (N : ℕ) (f : 𝓢(Point 2, F)) :
    Integrable (fun y : Place => ∫ t, majorant N f y t) :=
  (integrable_majorant_prod N f).integral_prod_left

def volumeCost : ℝ := 2^5 * (∫ y, spaceWeight y) * ∫ t, timeWeight t

theorem volumeCost_nonneg : 0 ≤ volumeCost :=
  mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun y => (spaceWeight_pos y).le))
    (integral_nonneg fun t => (timeWeight_pos t).le)

theorem integral_majorant (N : ℕ) (f : 𝓢(Point 2, F)) :
    (∫ y, ∫ t, majorant N f y t) = volumeCost * testSize N f := by
  simp only [majorant, integral_const_mul, integral_mul_const, volumeCost]
  ring

theorem slice_bound (N : ℕ) (f : 𝓢(Point 2, F)) (y : Place) :
    ∀ k ≤ N, ∀ t, ‖iteratedDeriv k (fun s => f (Plane.join s y)) t‖ ≤ majorant N f y t := by
  intro k hk t
  have hw : (1 + ‖y‖) ^ 3 * (1 + ‖t‖) ^ 2 ≤ (1 + ‖Plane.join t y‖) ^ 5 := by
    rw [show (5:ℕ) = 3 + 2 by rfl, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right (space_le y t) 1) 3)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (time_le y t) 1) 2)
      (by positivity) (by positivity)
  rw [majorant, spaceWeight, timeWeight, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  exact (mul_le_mul hw (slice_deriv f y k t) (norm_nonneg _) (by positivity)).trans
    (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5,N)) le_rfl hk f _)

theorem slice_value (N : ℕ) (f : 𝓢(Point 2, F)) (y : Place) (t : ℝ) :
    ‖f (Plane.join t y)‖ ≤ majorant N f y t := by
  simpa only [iteratedDeriv_zero] using slice_bound N f y 0 (Nat.zero_le _) t

theorem slice_integrable (f : 𝓢(Point 2, F)) (y : Place) :
    Integrable (fun t => f (Plane.join t y)) :=
  (integrable_majorant 0 f y).mono' (slice_smooth f y).continuous.aestronglyMeasurable
    (Eventually.of_forall (slice_value 0 f y))

end StressTensor.IsingIII.RealTime.Oscillation
end
