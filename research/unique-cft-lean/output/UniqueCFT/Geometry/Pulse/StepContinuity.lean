module

public import UniqueCFT.Geometry.Pulse.StepFrame
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Continuity across period boundaries and the exact differential relation
between the two frame parameters. The bend may have corners at the two
ends of the active interval. The displacement is differentiable there.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology


variable {h τ k x y a : ℝ}


theorem continuous_rise (τ : ℝ) : Continuous (rise τ) := by
  unfold rise
  fun_prop

theorem continuous_area (τ : ℝ) : Continuous (area τ) := by
  unfold area
  fun_prop

theorem continuous_bend (h k : ℝ) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    Continuous (bend h τ k) := by
  let f (x : ℝ) := rise τ x - (1 - 2 * τ) * x
  have hc : Continuous f := (continuous_rise τ).sub (continuous_const.mul continuous_id)
  have he : f 0 = f 1 := by
    simp [f, rise_start hτ.le (by linarith), rise_end hτ.le (by linarith)]
  have hu : Continuous (fun a : ℝ => f (Int.fract (a / h))) :=
    (hc.continuousOn.comp_fract'' he).comp (continuous_id.div_const h)
  exact (continuous_const.mul continuous_id).add (continuous_const.mul hu)

theorem continuous_drift (h k : ℝ) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    Continuous (drift h τ k) := by
  let f (x : ℝ) := area τ x - (1 - 2 * τ) * x ^ 2
  have hc : Continuous f := (continuous_area τ).sub (continuous_const.mul (continuous_id.pow 2))
  have he : f 0 = f 1 := by
    simp [f, area_start hτ.le (by linarith), area_end hτ.le (by linarith)]
  have hu : Continuous (fun a : ℝ => f (Int.fract (a / h))) :=
    (hc.continuousOn.comp_fract'' he).comp (continuous_id.div_const h)
  exact (continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul hu)

private theorem square_positive (x : ℝ) :
    HasDerivAt (fun t : ℝ => max 0 t ^ 2) (2 * max 0 x) x := by
  have hs (a : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a) a := by
    simpa using! (hasDerivAt_id' a).pow 2
  rcases lt_trichotomy x 0 with hl | rfl | hu
  · rw [max_eq_left hl.le, mul_zero]
    refine (hasDerivAt_const x ((0 : ℝ) ^ 2)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hl] with y hy
    exact congrArg (· ^ 2) (max_eq_left hy.le)
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro y hy
        simp [max_eq_left (show y ≤ 0 from hy)]
      · simp
    · have hd := hs 0
      rw [mul_zero] at hd
      apply hd.hasDerivWithinAt.congr
      · intro y hy
        rw [max_eq_right (show 0 ≤ y from hy)]
      · simp
  · rw [max_eq_right hu.le]
    refine (hs x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu] with y hy
    exact congrArg (· ^ 2) (max_eq_right hy.le)

theorem hasDerivAt_localArea (h τ x : ℝ) :
    HasDerivAt (localArea h τ) (2 * localRise h τ x) x := by
  have hs (a : ℝ) : HasDerivAt (fun t => max 0 (t - a) ^ 2) (2 * max 0 (x - a)) x := by
    simpa only [Function.comp_def, mul_one] using
      (square_positive (x - a)).comp x ((hasDerivAt_id' x).sub_const a)
  rw [localRise, mul_sub]
  exact (hs _).sub (hs _)


/-- Every point admits a position in a half-open period. -/
theorem decompose (hh : 0 < h) (a : ℝ) :
    ∃ (m : ℤ) (x : ℝ), 0 ≤ x ∧ x < h ∧ a = m * h + x := by
  refine ⟨⌊a / h⌋, a - (⌊a / h⌋ : ℝ) * h, ?_, ?_, by ring⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ hh).mp (Int.floor_le _))
  · linarith only [(div_lt_iff₀ hh).mp (Int.lt_floor_add_one (a / h))]

private theorem drift_deriv_join (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ)
    (hτ' : τ < 1 / 4) :
    HasDerivAt (drift h τ k) (2 * bend h τ k (m * h)) (m * h) := by
  let w := (m : ℝ) * h
  have hb : bend h τ k w = mean τ k * w := by
    simpa [w] using bend_shoulder k m hh hτ hτ' (x := 0) (by simp [mul_nonneg hτ.le hh.le])
  rw [show (m : ℝ) * h = w from rfl, hb]
  have hd := ((hasDerivAt_id' w).sub_const w).const_mul (2 * (mean τ k * w))
  rw [mul_one] at hd
  refine (hd.const_add (mean τ k * w ^ 2)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds w (mul_pos hτ hh)] with y hy
  have hy' : |y - w| ≤ τ * h := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
  simpa only [show (m : ℝ) * h = w from rfl, add_sub_cancel] using
    drift_shoulder k m hh hτ hτ' hy'

private theorem drift_deriv_inner (k : ℝ) (m : ℤ) (hh : 0 < h) (hτ : 0 < τ)
    (hτ' : τ < 1 / 4) (hx : 0 < x) (hx' : x < h) :
    HasDerivAt (drift h τ k) (2 * bend h τ k (m * h + x)) (m * h + x) := by
  let w := (m : ℝ) * h
  have hb := bend_frame k m hh hτ hτ' hx.le hx'.le
  rw [hb]
  let f := fun a : ℝ => a - w
  have hf : HasDerivAt f 1 (w + x) := (hasDerivAt_id' _).sub_const _
  have hf' : f (w + x) = x := add_sub_cancel_left _ _
  have hd := ((hf.const_mul (2 * (mean τ k * w))).const_add (mean τ k * w ^ 2)).add
    (((hasDerivAt_localArea h τ _).comp (w + x) hf).const_mul k)
  rw [hf', mul_one, mul_one, show 2 * (mean τ k * w) + k * (2 * localRise h τ x) =
    2 * (mean τ k * w + k * localRise h τ x) by ring] at hd
  refine hd.congr_of_eventuallyEq ?_
  have he : f ⁻¹' Ioo 0 h ∈ 𝓝 (w + x) :=
    hf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by rwa [hf']) (by rwa [hf']))
  filter_upwards [he] with y hy
  have hmem : f y ∈ Ioo 0 h := hy
  have ht := drift_frame k m hh hτ hτ' hmem.1.le hmem.2.le
  rw [show (m : ℝ) * h + f y = y by change w + (y - w) = y; ring] at ht
  exact ht

theorem hasDerivAt_drift (k a : ℝ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    HasDerivAt (drift h τ k) (2 * bend h τ k a) a := by
  obtain ⟨m, x, hx, hx', rfl⟩ := decompose hh a
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [add_zero]
    exact drift_deriv_join k m hh hτ hτ'
  · exact drift_deriv_inner k m hh hτ hτ' h hx'

theorem contDiff_drift (k : ℝ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    ContDiff ℝ 1 (drift h τ k) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun a => (hasDerivAt_drift k a hh hτ hτ').differentiableAt, ?_⟩
  rw [show deriv (drift h τ k) = fun a => 2 * bend h τ k a from
    funext fun a => (hasDerivAt_drift k a hh hτ hτ').deriv]
  exact continuous_const.mul (continuous_bend h k hτ hτ')

theorem drift_sub (k a b : ℝ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    drift h τ k b - drift h τ k a = 2 * ∫ x in a..b, bend h τ k x := by
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_drift k x hh hτ hτ')
    (continuous_const.mul (continuous_bend h k hτ hτ') |>.intervalIntegrable _ _)).symm

end UniqueCFT.Geometry.Pulse
end
