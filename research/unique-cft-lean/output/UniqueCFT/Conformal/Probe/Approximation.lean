module

public import UniqueCFT.Conformal.Probe.Smooth
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform replacement of derivatives by centered lattice differences
inside a smoothed probe. The constant controlling the microscopic
kernel is needed only on the doubled probe window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [IsAddHaarMeasure μ] (φ : ContDiffBump (0 : X))

theorem derivative_zero {z : X} (hz : φ.rOut < ‖z‖) :
    fderiv ℝ (φ.normed μ) z = 0 := by
  apply fderiv_of_notMem_tsupport
  simpa only [φ.tsupport_normed_eq, mem_closedBall, dist_zero_right, not_le] using hz

theorem centered_zero {z a : X} {h : ℝ} (hz : 2 * φ.rOut < ‖z‖)
    (ha : ‖a‖ ≤ 1) (hh : 0 < h) (hh' : h ≤ φ.rOut) :
    centered h a (φ.normed μ) z = 0 := by
  have hK : ContDiff ℝ 1 (φ.normed μ) := φ.contDiff_normed
  obtain ⟨t, ht, he⟩ := centered_eq_derivative (hK.differentiable one_ne_zero) hh a z
  have hs : ‖t • a‖ ≤ φ.rOut := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (ht.le.trans hh')
  have hw : φ.rOut < ‖z + t • a‖ := by
    have hw' := norm_sub_le (z + t • a) (t • a)
    rw [add_sub_cancel_right] at hw'
    linarith
  rw [he, derivative_zero μ φ hw]
  rfl

/-- The microscopic threshold may depend on the window, but is uniform
over all locally integrable signals, all centers and all unit directions
obeying the same local bound. -/
theorem smooth_centered_uniform {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ d → ∀ (f : X → ℝ) (x a : X),
      LocallyIntegrable f μ → ‖a‖ ≤ 1 →
      (∀ y ∈ closedBall x (2 * φ.rOut), |f y| ≤ C) →
      |fderiv ℝ (smooth μ φ f) x a -
        ∫ z, centered h a f (x - z) ∂shiftLaw μ φ| ≤ ε := by
  let m := μ.real (closedBall (0 : X) (2 * φ.rOut))
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let η := ε / (1 + C * m)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d, hd, hu⟩ := centered_uniform
    (show ContDiff ℝ 1 (φ.normed μ) from φ.contDiff_normed)
    φ.hasCompactSupport_normed hη
  refine ⟨min d φ.rOut, lt_min hd φ.rOut_pos, ?_⟩
  intro h hh hh' f x a hf ha hb
  obtain ⟨hhd, hhr⟩ := le_min_iff.mp hh'
  obtain ⟨hi, hde⟩ := smooth_derivative φ hf x a
  obtain ⟨hj, hce⟩ := smooth_centered φ hf h x a
  rw [← centered_smooth φ hf, hde, hce, ← integral_sub hi hj]
  have hm' := addHaar_real_closedBall_center μ x (2 * φ.rOut)
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall x (2 * φ.rOut)) (μ := μ) (by
      intro y hy
      have hz : 2 * φ.rOut < ‖x - y‖ := by
        simpa only [mem_closedBall, dist_comm y x, dist_eq_norm, not_le] using hy
      have hp := φ.rOut_pos
      rw [derivative_zero μ φ (by linarith : φ.rOut < ‖x - y‖),
        centered_zero μ φ hz ha hh hhr]
      simp)]
  refine (norm_setIntegral_le_of_norm_le_const (C := η * C)
    (isCompact_closedBall x _).measure_lt_top ?_).trans ?_
  · intro y hy
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul (hu h hh hhd a (x - y) ha) (hb y hy) (abs_nonneg _) hη.le
  · rw [hm', mul_assoc]
    change η * (C * m) ≤ ε
    have heq : η * (1 + C * m) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

end UniqueCFT.Probe
end
