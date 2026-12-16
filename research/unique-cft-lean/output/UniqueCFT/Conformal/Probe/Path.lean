module

public import UniqueCFT.Conformal.Probe.Velocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! A single path in the finite-dimensional configuration space.
Differentiation is applied to a fixed compact test of the kernel. The
error bound does not use any joint limit of the exterior posteriors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set Filter

/-- Uniform path time, with the endpoint convention of interval integrals. -/
def timeLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance timeLaw_probability : IsProbabilityMeasure timeLaw := by
  constructor
  rw [timeLaw, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

theorem timeLaw_ae : ∀ᵐ t ∂timeLaw, t ∈ Icc (0 : ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht

theorem path_comparison {W : Type*} [MeasurableSpace W]
    {ν : Measure W} [IsProbabilityMeasure ν] {F d : ℝ → ℝ} {U : ℝ × W → ℝ}
    {ε : ℝ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (d t) t)
    (hc : ContinuousOn d (Icc 0 1)) (hu : Integrable U (timeLaw.prod ν))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, |d t - ∫ w, U (t, w) ∂ν| ≤ ε) :
    |F 1 - F 0 - ∫ p, U p ∂timeLaw.prod ν| ≤ ε := by
  have hint : IntervalIntegrable d volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hi : Integrable d timeLaw := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mp hint
  have hFTC : (∫ t, d t ∂timeLaw) = F 1 - F 0 := by
    rw [timeLaw, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by rwa [uIcc_of_le zero_le_one]) hint
  rw [← hFTC, integral_prod _ hu, ← integral_sub hi hu.integral_prod_left,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · filter_upwards [timeLaw_ae] with t ht
    rw [Real.norm_eq_abs]
    exact he _ ht
  · rw [probReal_univ, mul_one]

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]

/-- The sample of the simultaneous lattice derivative at time t and
translation z. The shift is common to all coordinate derivatives. -/
def sample (h : ℝ) (e : I → X) (v : ℝ → X → I → ℝ)
    (f : X → ℝ) (α : ℝ → X) (p : ℝ × X) : ℝ :=
  directional h e (v p.1) f (α p.1 - p.2)

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  (μ : Measure X) [IsAddHaarMeasure μ] (φ : ContDiffBump (0 : X))
  {C ε : ℝ}

/-- The same threshold works on every trajectory, with only a local
modulus for each endpoint and for the velocities on the probe window. -/
theorem path_uniform (hC : 0 ≤ C) (he : 0 < ε)
    (e : I → X) (he' : ∀ i, ‖e i‖ ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ d →
      ∀ (f : X → ℝ) (α : ℝ → X) (v : ℝ → X → I → ℝ),
      LocallyIntegrable f μ →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt α (vector e (v t (α t))) t) →
      ContinuousOn (fun t => vector e (v t (α t))) (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, Measurable fun y => v t y i) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (α t) (2 * φ.rOut), |f y| ≤ C) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |v t (α t) i| ≤ C) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ y ∈ ball (α t) φ.rOut, |v t (α t) i - v t y i| ≤ ε) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ y ∈ ball (α t) φ.rOut, |centered h (e i) f y| ≤ C) →
      (∀ y ∈ ball (α 0) φ.rOut, |f y - f (α 0)| ≤ ε) →
      (∀ y ∈ ball (α 1) φ.rOut, |f y - f (α 1)| ≤ ε) →
      Integrable (sample h e v f α) (timeLaw.prod (shiftLaw μ φ)) →
      |f (α 1) - f (α 0) - ∫ p, sample h e v f α p ∂timeLaw.prod (shiftLaw μ φ)| ≤
        2 * ε + Fintype.card I * (2 * C * ε) := by
  obtain ⟨d, hd, hu⟩ := directional_uniform φ μ hC he e he'
  refine ⟨d, hd, ?_⟩
  intro h hh hh' f α v hf hα hc mv hbg hv hvc hb h₀ h₁ hi
  let F := smooth μ φ f
  let w (t : ℝ) := vector e (v t (α t))
  have hF : ContDiff ℝ 1 F :=
    φ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hf
  have hΦ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F ∘ α) (fderiv ℝ F (α t) (w t)) t :=
    ((hF.differentiable one_ne_zero) (α t)).hasFDerivAt.comp_hasDerivAt t (hα t ht)
  have hαc : ContinuousOn α (Icc (0 : ℝ) 1) := HasDerivAt.continuousOn hα
  have hd' : ContinuousOn (fun t => fderiv ℝ F (α t) (w t)) (Icc 0 1) :=
    ((hF.continuous_fderiv one_ne_zero).comp_continuousOn hαc).clm_apply hc
  have hu' := path_comparison hΦ hd' hi fun t ht =>
    hu h hh hh' f (v t) (α t) hf (mv t ht) (hbg t ht) (hv t ht) (hvc t ht) (hb t ht)
  have hu₀ := smooth_close φ hf.aestronglyMeasurable h₀
  have hu₁ := smooth_close φ hf.aestronglyMeasurable h₁
  simp only [Function.comp_apply, F] at hu'
  rw [abs_le] at hu₀ hu₁ hu' ⊢
  constructor <;> linarith

end UniqueCFT.Probe
end
