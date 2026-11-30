module

public import NonzeroQFT.SpectralJumpKernel
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! The delayed Laplace representation yields resolvent tails by Fubini. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NonzeroQFT

/-- The ordinary Fourier phase in the time variable. -/
def spectralBranchPhase (q : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * q * t)

theorem norm_spectralBranchPhase (q : ℂ) (t : ℝ) :
    ‖spectralBranchPhase q t‖ = Real.exp (q.im * t) := by
  simp [spectralBranchPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- A finite positive spectral measure's Laplace transform in complex notation. -/
def spectralBranchLaplace (μ : FiniteMeasure ℝ) (t : ℝ) : ℂ :=
  ∫ E : ℝ, Complex.exp (-((t * E : ℝ) : ℂ)) ∂μ.toMeasure

theorem spectralBranchLaplace_eq_real (μ : FiniteMeasure ℝ) (t : ℝ) :
    spectralBranchLaplace μ t =
      ((∫ E : ℝ, Real.exp (-t * E) ∂μ.toMeasure : ℝ) : ℂ) := by
  rw [spectralBranchLaplace, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun E => by
    change Complex.exp (-((t * E : ℝ) : ℂ)) = ((Real.exp (-t * E) : ℝ) : ℂ)
    rw [neg_mul, Complex.ofReal_exp, Complex.ofReal_neg])

private theorem phase_mul_laplace (μ : FiniteMeasure ℝ) (q : ℝ) (t : ℝ) :
    spectralBranchPhase q t * spectralBranchLaplace μ t =
      ∫ E : ℝ, Complex.exp (-((E : ℂ) + Complex.I * q) * t) ∂μ.toMeasure := by
  rw [spectralBranchLaplace, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  simp only [spectralBranchPhase, ← Complex.exp_add, Complex.ofReal_mul]
  congr 1
  ring

private theorem integrable_fourierLaplaceKernel (μ : FiniteMeasure ℝ) {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ E ∂μ.toMeasure, m ≤ E) (q : ℝ) :
    Integrable (fun z : ℝ × ℝ => Complex.exp (-((z.2 : ℂ) + Complex.I * q) * z.1))
      ((volume.restrict (Ioi 0)).prod μ.toMeasure) := by
  have hdom := (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hm) 0).comp_fst μ.toMeasure
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) (by fun_prop))).2
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  filter_upwards [hμ] with E hE
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    add_zero, sub_zero, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hE ht']

private theorem integrable_fourierLaplace (μ : FiniteMeasure ℝ) {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ E ∂μ.toMeasure, m ≤ E) (q : ℝ) :
    IntegrableOn (fun t : ℝ => spectralBranchPhase q t * spectralBranchLaplace μ t) (Ioi 0) := by
  simp_rw [phase_mul_laplace]
  exact (integrable_fourierLaplaceKernel μ hm hμ q).integral_prod_left

/-- Fourier transformation of a positive-time Laplace tail gives its energy Cauchy transform. -/
theorem integral_fourierLaplace_eq_spectralCauchyTransform (μ : FiniteMeasure ℝ)
    {m : ℝ} (hm : 0 < m) (hμ : ∀ᵐ E ∂μ.toMeasure, m ≤ E) (q : ℝ) :
    (∫ t in Ioi (0 : ℝ), spectralBranchPhase q t * spectralBranchLaplace μ t) =
      spectralCauchyTransform μ.toMeasure q := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∫ E : ℝ,
        Complex.exp (-((E : ℂ) + Complex.I * q) * t) ∂μ.toMeasure := by
      simp_rw [phase_mul_laplace]
    _ = ∫ E : ℝ, (∫ t in Ioi (0 : ℝ), Complex.exp (-((E : ℂ) + Complex.I * q) * t))
        ∂μ.toMeasure :=
      integral_integral_swap (f := fun (t E : ℝ) =>
        Complex.exp (-((E : ℂ) + Complex.I * q) * t)) (integrable_fourierLaplaceKernel μ hm hμ q)
    _ = _ := by
      unfold spectralCauchyTransform
      refine integral_congr_ae ?_
      filter_upwards [hμ] with E hE
      have hneg : (-((E : ℂ) + Complex.I * q)).re < 0 := by
        simpa [Complex.mul_re] using neg_neg_iff_pos.mpr (hm.trans_le hE)
      rw [integral_exp_mul_complex_Ioi hneg]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- The same tail identity for a finite complex linear combination of positive measures. -/
theorem integral_fourierLaplace_sum {κ : Type*} [Fintype κ] (c : κ → ℂ)
    (μ : κ → FiniteMeasure ℝ) {m : ℝ} (hm : 0 < m)
    (hμ : ∀ k, ∀ᵐ E ∂(μ k).toMeasure, m ≤ E) (q : ℝ) :
    (∫ t in Ioi (0 : ℝ), spectralBranchPhase q t *
      ∑ k, c k * spectralBranchLaplace (μ k) t) =
      ∑ k, c k * spectralCauchyTransform (μ k).toMeasure q := by
  have heq (t : ℝ) : spectralBranchPhase q t * ∑ k, c k * spectralBranchLaplace (μ k) t =
      ∑ k, c k * (spectralBranchPhase q t * spectralBranchLaplace (μ k) t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [heq]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_fourierLaplace_eq_spectralCauchyTransform
      _ hm (hμ _) q]
  · intro k _
    exact (integrable_fourierLaplace (μ k) hm (hμ k) q).const_mul (c k)

end NonzeroQFT
