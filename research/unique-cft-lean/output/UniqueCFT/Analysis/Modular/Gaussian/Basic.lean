module

public import UniqueCFT.Analysis.Modular.Scalar
import Mathlib.Tactic.Linarith

/-!
# Gaussian multipliers on the compact modular interval

Completing the square bounds the exponential uniformly in the logarithmic
frequency. The prefactor then controls both endpoints, where the logarithm
itself does not have a finite limit.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex
open scoped Topology

theorem wave_bound (z : ℂ) (s : ℝ) :
    ‖wave z s‖ ≤ Real.sqrt (s * (1 - s)) * Real.exp (z.re ^ 2 / 4) := by
  rw [wave, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Contour.phi, Complex.norm_exp, Real.exp_le_exp]
  simp only [sq, sub_re, neg_re, neg_im, mul_re, ofReal_re, ofReal_im, neg_zero, mul_zero,
    sub_zero]
  nlinarith only [sq_nonneg (logRatio s - z.re / 2)]

theorem continuous_wave : Continuous (fun p : ℂ × ℝ => wave p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p.2 * (1 - p.2) = 0
  · change Tendsto (fun q : ℂ × ℝ => wave q.1 q.2) (𝓝 p) (𝓝 (wave p.1 p.2))
    have hw : wave p.1 p.2 = 0 := by simp [wave, h]
    rw [hw, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => wave_bound q.1 q.2) ?_
    have hc : Continuous (fun q : ℂ × ℝ =>
        Real.sqrt (q.2 * (1 - q.2)) * Real.exp (q.1.re ^ 2 / 4)) := by fun_prop
    simpa only [h, Real.sqrt_zero, zero_mul] using hc.tendsto p
  · obtain ⟨hs, ht⟩ := mul_ne_zero_iff.mp h
    have hl : ContinuousAt (fun q : ℂ × ℝ => logRatio q.2) p :=
      ((continuousAt_const.sub continuousAt_snd).div continuousAt_snd hs).log
        (div_ne_zero ht hs)
    unfold wave Contour.phi
    fun_prop

/-- Multipliers in continuous functional calculus for the bounded transform. -/
def waveMap (z : ℂ) : C(Axis, ℂ) :=
  ⟨fun s => wave z s.val, continuous_wave.comp
    (continuous_const.prodMk continuous_subtypeVal)⟩

@[simp] theorem waveMap_apply (z : ℂ) (s : Axis) : waveMap z s = wave z s.val := rfl

theorem continuous_waveMap : Continuous waveMap :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_wave.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd)))

theorem norm_waveMap_le (z : ℂ) : ‖waveMap z‖ ≤ Real.exp (z.re ^ 2 / 4) := by
  refine ((waveMap z).norm_le (Real.exp_pos _).le).mpr fun s => (wave_bound z s).trans ?_
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  rw [Real.sqrt_le_one]
  nlinarith only [sq_nonneg (s.val - 1 / 2)]

theorem waveMap_bound (r : ℝ) (_hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ r → ‖waveMap z‖ ≤ C := by
  refine ⟨_, Real.exp_pos (r ^ 2 / 4), fun z hz => (norm_waveMap_le z).trans ?_⟩
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2)
    (by norm_num)

end UniqueCFT.Modular
end
