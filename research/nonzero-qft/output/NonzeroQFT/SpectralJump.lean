module

public import NonzeroQFT.SpectralJumpIntegral
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# No spectral mass across a common Cauchy continuation

A common continuous extension of both off-axis branches excludes the
corresponding energies from the support. This is the positive-measure part
of the Stieltjes inversion argument in the rotation audit.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal

namespace NonzeroQFT

private theorem exists_small_jump {G : ℂ → ℂ} {U : Set ℂ} {t r η : ℝ}
    (hG : ContinuousOn G U) (hsub : closedBall ((t : ℂ) * I) (3 * r) ⊆ U)
    (hr : 0 < r) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∀ x ∈ Icc (t - 2 * r) (t + 2 * r),
      ((-ε : ℝ) : ℂ) + (x : ℂ) * I ∈ U ∧ (ε : ℂ) + (x : ℂ) * I ∈ U ∧
      dist (G (((-ε : ℝ) : ℂ) + (x : ℂ) * I)) (G ((ε : ℂ) + (x : ℂ) * I)) < η := by
  have hu := (isCompact_closedBall ((t : ℂ) * I) (3 * r)).uniformContinuousOn_of_continuous
    (hG.mono hsub)
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  let ε : ℝ := min r (δ / 4)
  have hε : 0 < ε := lt_min hr (by positivity)
  have hεr : ε ≤ r := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := min_le_right _ _
  refine ⟨ε, hε, hεr, fun x hx => ?_⟩
  have hmem (u : ℝ) (hu : |u| ≤ r) :
      (u : ℂ) + (x : ℂ) * I ∈ closedBall ((t : ℂ) * I) (3 * r) := by
    rw [mem_closedBall, dist_eq_norm]
    have heq : (u : ℂ) + (x : ℂ) * I - (t : ℂ) * I =
        (u : ℂ) + ((x - t : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]
    have hxt : |x - t| ≤ 2 * r := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc
      ‖(u : ℂ) + ((x - t : ℝ) : ℂ) * I‖ ≤ ‖(u : ℂ)‖ + ‖((x - t : ℝ) : ℂ) * I‖ :=
        norm_add_le _ _
      _ = |u| + |x - t| := by
        simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 * r := by linarith
  have hneg := hmem (-ε) (by simpa [abs_of_pos hε] using hεr)
  have hpos := hmem ε (by simpa [abs_of_pos hε] using hεr)
  refine ⟨hsub hneg, hsub hpos, hδG _ hneg _ hpos ?_⟩
  rw [dist_eq_norm]
  have heq : ((-ε : ℝ) : ℂ) + (x : ℂ) * I - ((ε : ℂ) + (x : ℂ) * I) =
      ((-ε - ε : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : -ε - ε ≤ 0)]
  linarith

/-- A common continuation on a neighborhood of `t * I` excludes `t` from the
support of the positive energy measure. Continuity of the continuation suffices. -/
theorem notMem_support_of_spectralCauchy_extension {μ : Measure ℝ} [IsFiniteMeasure μ]
    {U : Set ℂ} {G : ℂ → ℂ} {t : ℝ} (hU : IsOpen U) (ht : (t : ℂ) * I ∈ U)
    (hG : ContinuousOn G U)
    (heq : EqOn G (spectralCauchyTransform μ) (U ∩ {q | q.re ≠ 0})) :
    t ∉ μ.support := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU _ ht
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : closedBall ((t : ℂ) * I) (3 * r) ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  let S := Icc (t - r) (t + r)
  let T := Icc (t - 2 * r) (t + 2 * r)
  intro hs
  have hmass : 0 < μ S :=
    (Measure.mem_support_iff_forall _).mp hs S (Icc_mem_nhds (by linarith) (by linarith))
  have hm : 0 < μ.real S := ENNReal.toReal_pos hmass.ne' (measure_ne_top μ S)
  let η := μ.real S / (8 * r)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨ε, hε, hεr, hjump⟩ := exists_small_jump hG hsub hr hη
  have hle (x : ℝ) (hx : x ∈ T) :
      ∫⁻ E, ENNReal.ofReal (spectralJumpKernel ε x E) ∂μ ≤ ENNReal.ofReal η := by
    obtain ⟨hleft, hright, hdist⟩ := hjump x hx
    have heq_left := heq ⟨hleft, by simp [Complex.mul_re, hε.ne']⟩
    have heq_right := heq ⟨hright, by simp [Complex.mul_re, hε.ne']⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_spectralJumpKernel hε x)
      (ae_of_all _ (spectralJumpKernel_nonneg hε.le x)),
      ← spectralCauchyTransform_jump hε x, ← heq_left, ← heq_right]
    apply ENNReal.ofReal_le_ofReal
    exact (Complex.im_le_norm _).trans (by simpa only [dist_eq_norm] using hdist.le)
  have hbound : μ S ≤ ENNReal.ofReal (η * (4 * r)) := by
    calc
      μ S ≤ ∫⁻ x in T, ∫⁻ E, ENNReal.ofReal (spectralJumpKernel ε x E) ∂μ ∂volume :=
        measure_Icc_le_lintegral_spectralJumpKernel hε (by linarith) (by linarith)
      _ ≤ ∫⁻ _ in T, ENNReal.ofReal η ∂volume := setLIntegral_mono' measurableSet_Icc hle
      _ = ENNReal.ofReal (η * (4 * r)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hη.le]
        congr 2
        ring
  have hhalf : η * (4 * r) = μ.real S / 2 := by
    dsimp [η]
    field_simp
    ring
  rw [hhalf] at hbound
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  change μ.real S ≤ μ.real S / 2 at h
  linarith

/-- The positive measure gives zero mass to an energy interval if the two
branches have a common continuous extension across its imaginary image. -/
theorem measure_Ioo_eq_zero_of_spectralCauchy_extension {μ : Measure ℝ} [IsFiniteMeasure μ]
    {U : Set ℂ} {G : ℂ → ℂ} {a b : ℝ} (hU : IsOpen U)
    (hinterval : ∀ t ∈ Ioo a b, (t : ℂ) * I ∈ U)
    (hG : ContinuousOn G U)
    (heq : EqOn G (spectralCauchyTransform μ) (U ∩ {q | q.re ≠ 0})) :
    μ (Ioo a b) = 0 :=
  measure_mono_null
    (fun t ht => notMem_support_of_spectralCauchy_extension hU (hinterval t ht) hG heq)
    Measure.measure_compl_support

end NonzeroQFT
