module

public import UniqueCFT.Selection.PotentialDerivative
public import UniqueCFT.Selection.PotentialSmoothing
import Mathlib.Tactic.Linarith

/-! Testing a potential in a quiet window. A uniform bound of the
radius-averaging error by the derivative plus a small residual allows
signed time tests of mass one. In particular, the Green correction
recovers a compact test of the unsmoothed potential. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Interval Topology

section Window

variable {M w A : ℝ → ℝ} {T : ℕ} {e t C W r ε : ℝ}

/-- Estimate a single test. Neither the time weight nor the observations
need to have a fixed sign. -/
theorem SlopeControl.test_bound (h : SlopeControl M T e) (ht : (T : ℝ) ≤ t - 1)
    (hw : Continuous w) (hm : (∫ s in (-1 : ℝ)..1, w s) = 1)
    (hW : ∀ s ∈ Icc (-1 : ℝ) 1, |w s| ≤ W)
    (hC : 0 ≤ C) (hr : r ≤ ε)
    (hi : IntervalIntegrable (fun s => w s * A s) volume (-1) 1)
    (ha : ∀ s ∈ Icc (-1 : ℝ) 1, |A s - M (t + s)| ≤ C * (deriv M (t + s) + r))
    (hf : ∀ s ∈ Icc (-1 : ℝ) 1, |M (t + s) - M t| ≤ ε) :
    |(∫ s in (-1 : ℝ)..1, w s * A s) - M t| ≤ W * (C * 4 + 2) * ε := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hW' : 0 ≤ W := (abs_nonneg _).trans (hW (-1) ⟨le_rfl, hle⟩)
  have htt : t + -1 ≤ t + 1 := add_le_add_right hle _
  have hd := h.integrable_deriv (show (T : ℝ) ≤ t + -1 by rwa [← sub_eq_add_neg]) htt
  have hd' : IntervalIntegrable (fun s => deriv M (t + s)) volume (-1) 1 := by
    simpa only [add_sub_cancel_left] using hd.comp_add_left t
  have hdiff : ∀ x ∈ [[t + -1, t + 1]], DifferentiableAt ℝ M x := by
    rw [uIcc_of_le htt]
    exact fun x hx => h.diff _ ((show (T : ℝ) ≤ t + -1 by rwa [← sub_eq_add_neg]).trans hx.1)
  have hc := ((hd'.add (intervalIntegrable_const (c := r))).const_mul C).add
    (intervalIntegrable_const (c := ε))
  have hw' := (hw.intervalIntegrable (μ := volume) (-1) 1).mul_const (M t)
  have htest := intervalIntegral.integral_mono_on hle
    (hi.sub hw').abs (hc.const_mul W) (by
      intro s hs
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hW s hs) ((abs_sub_le _ (M (t + s)) _).trans
        (add_le_add (ha s hs) (hf s hs))) (abs_nonneg _) hW')
  have hbound := (intervalIntegral.abs_integral_le_integral_abs hle).trans htest
  rw [intervalIntegral.integral_sub hi hw', intervalIntegral.integral_mul_const, hm, one_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hd'.add intervalIntegrable_const).const_mul C) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hd' intervalIntegrable_const,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_deriv_eq_sub hdiff hd,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul] at hbound
  refine hbound.trans ?_
  rw [mul_assoc W]
  apply mul_le_mul_of_nonneg_left _ hW'
  have h₁ := (abs_le.mp (hf 1 ⟨hle, le_rfl⟩)).2
  have h₂ := (abs_le.mp (hf (-1) ⟨le_rfl, hle⟩)).1
  have hull : M (t + 1) - M (t + -1) + (1 - -1) * r ≤ 4 * ε := by
    linarith only [h₁, h₂, hr]
  linarith only [mul_le_mul_of_nonneg_left hull hC]

end Window

variable {M : ℕ → ℝ → ℝ} {T L k : ℕ → ℕ} {e t r : ℕ → ℝ} {C α : ℝ}
  {w φ : ℝ → ℝ} {A : ℕ → ℝ → ℝ}

/-- Replace the table value by a signed time test along a quiet sequence. -/
theorem PotentialControl.test_limit (h : PotentialControl M T L e)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence M T L k t)
    (hw : Continuous w) (hm : (∫ s in (-1 : ℝ)..1, w s) = 1) (hC : 0 ≤ C)
    (hr : Tendsto r atTop (𝓝 0))
    (hi : ∀ᶠ j in atTop, IntervalIntegrable (fun s => w s * A j s) volume (-1) 1)
    (ha : ∀ᶠ j in atTop, ∀ s ∈ Icc (-1 : ℝ) 1, |A j s - M (k j) (t j + s)| ≤
      C * (deriv (M (k j)) (t j + s) + r j)) :
    Tendsto (fun j => (∫ s in (-1 : ℝ)..1, w s * A j s) - M (k j) (t j)) atTop (𝓝 0) := by
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw.continuousOn
  simp only [Real.norm_eq_abs] at hW
  have hW' : 0 ≤ W := (abs_nonneg _).trans (hW 0 (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let B := W * (C * 4 + 2)
  have hB : 0 < B + 1 := by unfold B; positivity
  let ε := δ / (B + 1)
  have hε : 0 < ε := div_pos hδ hB
  have hsmall : B * ε < δ := by
    have heq : ε * (B + 1) = δ := div_mul_cancel₀ _ hB.ne'
    linarith only [heq, hε]
  filter_upwards [hk.eventually h.slope, hk.eventually h.pos, ht.late, ht.flat ε hε,
    hr.eventually (gt_mem_nhds hε), hi, ha] with j hs hL ht' hf hr' hi' ha'
  have hL' : (1 : ℝ) ≤ L (k j) := by exact_mod_cast hL
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ hsmall
  refine hs.test_bound (by linarith only [ht', hL']) hw hm hW hC hr'.le hi' ha' ?_
  intro s hs'
  apply (hf (t j + s) ?_).le
  rw [add_sub_cancel_left]
  exact (abs_le.mpr hs').trans hL'

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω} [∀ j, SFinite (μ j)]
  {ξ H : ℕ → Ω → ℝ}

/-- Test the raw observations directly. Exponential smoothing is removed
by the Green identity, without differentiating the raw observations. -/
theorem PotentialControl.raw_test_limit (h : PotentialControl M T L e)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence M T L k t)
    (hφ : TimeTest φ) (hα : 0 < α) (hC : 0 ≤ C) (hr : Tendsto r atTop (𝓝 0))
    (hi : ∀ᶠ j in atTop, Measurable (ξ j) ∧ Measurable (H j) ∧
      Integrable (fun z => timeKernel α (ξ j z) * H j z) (μ j))
    (ha : ∀ᶠ j in atTop, ∀ s ∈ Icc (-1 : ℝ) 1,
      |timeAverage α (μ j) (ξ j) (H j) s - M (k j) (t j + s)| ≤
      C * (deriv (M (k j)) (t j + s) + r j)) :
    Tendsto (fun j => (∫ z, φ (ξ j z) * H j z ∂μ j) - M (k j) (t j)) atTop (𝓝 0) := by
  have htest := h.test_limit hk ht (hφ.continuous_corrected α)
    (hφ.mass_corrected α) hC hr
    (hi.mono fun _ hj => hφ.integrable_average hα hj.1 hj.2.1 hj.2.2) ha
  refine htest.congr' ?_
  filter_upwards [hi] with j hj
  rw [hφ.unsmooth hα hj.1 hj.2.1 hj.2.2]

end UniqueCFT.Selection
end
