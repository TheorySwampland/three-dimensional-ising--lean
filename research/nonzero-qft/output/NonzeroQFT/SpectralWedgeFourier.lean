module

public import NonzeroQFT.SpectralWedgeDecay
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The inverse Fourier integral on a diamond in logarithmic coordinates

In the Fourier convention with character `exp (2π i x·ξ)`, a weighted square
integral with weight `exp (2π α ‖ξ‖∞)` on the amplitude supplies absolute
convergence and joint complex differentiability when `|Im a| + |Im b| < α`.
This is the inverse-transform step between (A11) and (A12) in the rotation audit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NonzeroQFT.SpectralWedge

private abbrev frequency : ℝ := 2 * Real.pi

private theorem frequency_pos : 0 < frequency := mul_pos (by norm_num) Real.pi_pos

/-- The positive-sign, two-dimensional inverse Fourier integrand. -/
def spectralWedgeIntegrand (f : ℝ × ℝ → ℂ) (z : ℂ × ℂ) (p : ℝ × ℝ) : ℂ :=
  f p * Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
    (z.1 * (p.1 : ℂ) + z.2 * (p.2 : ℂ)))

/-- The inverse Fourier integral continued in both logarithmic coordinates. -/
def spectralWedgeIntegral (f : ℝ × ℝ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, spectralWedgeIntegrand f z p

private def phase (p : ℝ × ℝ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  ((frequency : ℂ) * Complex.I) •
    ((p.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (p.2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

private lemma phase_apply (p : ℝ × ℝ) (z : ℂ × ℂ) :
    phase p z = (frequency : ℂ) * Complex.I *
      (z.1 * (p.1 : ℂ) + z.2 * (p.2 : ℂ)) := by
  simp [phase, mul_comm]
  ring

private lemma integrand_eq (f : ℝ × ℝ → ℂ) (z : ℂ × ℂ) (p : ℝ × ℝ) :
    spectralWedgeIntegrand f z p = f p * Complex.exp (phase p z) := by
  rw [phase_apply]
  rfl

private lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private lemma integrand_aestronglyMeasurable {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (z : ℂ × ℂ) :
    AEStronglyMeasurable (spectralWedgeIntegrand f z) volume := by
  apply hf.mul
  exact Continuous.aestronglyMeasurable (by fun_prop)

private lemma phase_norm_le (p : ℝ × ℝ) : ‖phase p‖ ≤ (2 * frequency) * ‖p‖ := by
  have hf : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hs : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  unfold phase
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos frequency_pos]
  calc
    _ ≤ frequency * (‖(p.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ‖ +
        ‖(p.2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) frequency_pos.le
    _ ≤ frequency * (‖p‖ + ‖p‖) := by
      gcongr
      · simpa only [norm_smul, Complex.norm_real] using
          (mul_le_mul (norm_fst_le p) hf (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
      · simpa only [norm_smul, Complex.norm_real] using
          (mul_le_mul (norm_snd_le p) hs (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by ring

private lemma phase_re_le (z : ℂ × ℂ) (p : ℝ × ℝ) :
    (phase p z).re ≤ frequency * (|z.1.im| + |z.2.im|) * ‖p‖ := by
  have hterm (a b : ℝ) (hb : |b| ≤ ‖p‖) : -(a * b) ≤ |a| * ‖p‖ := calc
    _ ≤ |a * b| := neg_le_abs _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have h₁ := hterm z.1.im p.1 (norm_fst_le p)
  have h₂ := hterm z.2.im p.2 (norm_snd_le p)
  rw [phase_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    add_zero, zero_add, sub_zero, zero_sub, mul_one]
  calc
    _ = frequency * (-(z.1.im * p.1) + -(z.2.im * p.2)) := by ring
    _ ≤ frequency * (|z.1.im| * ‖p‖ + |z.2.im| * ‖p‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) frequency_pos.le
    _ = _ := by ring

/-- Uniform domination up to any closed smaller diamond of imaginary parts. -/
theorem norm_spectralWedgeIntegrand_le (f : ℝ × ℝ → ℂ) {z : ℂ × ℂ} {β : ℝ}
    (hz : |z.1.im| + |z.2.im| ≤ β) (p : ℝ × ℝ) :
    ‖spectralWedgeIntegrand f z p‖ ≤ ‖f p‖ * Real.exp ((2 * Real.pi * β) * ‖p‖) := by
  rw [integrand_eq, norm_mul, Complex.norm_exp]
  gcongr
  exact (phase_re_le z p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz frequency_pos.le) (norm_nonneg _))

/-- Absolute convergence of the inverse integral at every point of the open diamond. -/
theorem integrable_spectralWedgeIntegrand {α : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (h₂ : SpectralWedgeL2 (2 * Real.pi * α) f)
    {z : ℂ × ℂ} (hz : |z.1.im| + |z.2.im| < α) :
    Integrable (spectralWedgeIntegrand f z) volume := by
  apply (spectralWedge_majorant_integrable h₂
    (mul_lt_mul_of_pos_left hz frequency_pos)).mono' (integrand_aestronglyMeasurable hf z)
  refine ae_of_all _ fun p => (norm_spectralWedgeIntegrand_le f le_rfl p).trans ?_
  apply le_mul_of_one_le_right (by positivity)
  linarith [norm_nonneg p]

/-- The two-complex-variable Fréchet derivative exists throughout the logarithmic diamond. -/
theorem differentiableOn_spectralWedgeIntegral {α : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (h₂ : SpectralWedgeL2 (2 * Real.pi * α) f) :
    DifferentiableOn ℂ (spectralWedgeIntegral f) {z : ℂ × ℂ | |z.1.im| + |z.2.im| < α} := by
  intro z hz
  obtain ⟨β, hzβ, hβα⟩ := exists_between (show |z.1.im| + |z.2.im| < α from hz)
  let U := {w : ℂ × ℂ | |w.1.im| + |w.2.im| < β}
  have hU : U ∈ 𝓝 z := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hzβ
  let D (w : ℂ × ℂ) (p : ℝ × ℝ) := spectralWedgeIntegrand f w p • phase p
  let B (p : ℝ × ℝ) := (2 * frequency) * (‖f p‖ * Real.exp (frequency * β * ‖p‖) * (1 + ‖p‖))
  apply DifferentiableAt.differentiableWithinAt
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := spectralWedgeIntegrand f) (F' := D) (bound := B) hU
    (.of_forall (integrand_aestronglyMeasurable hf)) (integrable_spectralWedgeIntegrand hf h₂ hz)
    ((integrand_aestronglyMeasurable hf z).smul continuous_phase.aestronglyMeasurable) ?_
    ((spectralWedge_majorant_integrable h₂
      (mul_lt_mul_of_pos_left hβα frequency_pos)).const_mul _) ?_).differentiableAt
  · refine ae_of_all _ fun p w hw => ?_
    change |w.1.im| + |w.2.im| < β at hw
    dsimp only [D, B]
    rw [norm_smul]
    calc
      _ ≤ (‖f p‖ * Real.exp (frequency * β * ‖p‖)) * ((2 * frequency) * ‖p‖) :=
        mul_le_mul (norm_spectralWedgeIntegrand_le f hw.le p) (phase_norm_le p)
          (norm_nonneg _) (by positivity)
      _ ≤ (‖f p‖ * Real.exp (frequency * β * ‖p‖)) * ((2 * frequency) * (1 + ‖p‖)) := by
        gcongr
        linarith
      _ = _ := by ring
  · refine ae_of_all _ fun p w _ => ?_
    simpa only [D, integrand_eq, ← mul_smul, Pi.smul_def, smul_eq_mul] using
      ((phase p).hasFDerivAt.cexp.const_smul (f p) :
        HasFDerivAt _ (f p • (Complex.exp (phase p w) • phase p)) w)

end NonzeroQFT.SpectralWedge
