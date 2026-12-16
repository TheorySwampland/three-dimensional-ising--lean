module

public import UniqueCFT.Observation.CellCovariance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration

/-! Removing observation noise from a spatial mixing estimate.
Conditional on the signal, only the two particular observation functions
must be independent. No independence of successive cells is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

variable {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]

/-- Average an observable over the noise at fixed signal. -/
def noiseMean (ν : Measure W) (U : S × W → ℝ) (σ : S) : ℝ :=
  ∫ w, U (σ, w) ∂ν

variable {μ : Measure S} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U V : S × W → ℝ} {D : ℝ}

theorem noiseMean_memLp (hU : MemLp U 2 (μ.prod ν)) :
    MemLp (noiseMean ν U) 2 μ := by
  have hi := hU.integrable (by norm_num)
  have hm : AEStronglyMeasurable (noiseMean ν U) μ :=
    hi.integral_prod_left.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr
    (hU.integrable_sq.integral_prod_left.mono' (hm.pow 2) ?_)
  filter_upwards [hi.prod_right_ae, hU.integrable_sq.prod_right_ae] with σ hσ hs
  have hσ' : MemLp (fun w => U (σ, w)) 2 ν :=
    (memLp_two_iff_integrable_sq hσ.aestronglyMeasurable).mpr hs
  have hv := variance_nonneg (fun w => U (σ, w)) ν
  rw [variance_eq_sub hσ'] at hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp hv

theorem integral_abs_noiseMean_le (hU : Integrable U (μ.prod ν)) :
    (∫ σ, |noiseMean ν U σ| ∂μ) ≤ ∫ x, |U x| ∂μ.prod ν := by
  rw [integral_prod _ hU.abs]
  exact integral_mono hU.integral_prod_left.abs hU.abs.integral_prod_left
    (fun _ => abs_integral_le_integral_abs)

/-- Conditional factorization identifies the full covariance with that of
the noise-averaged spin functions. -/
theorem covariance_noiseMean (hU : MemLp U 2 (μ.prod ν)) (hV : MemLp V 2 (μ.prod ν))
    (h : ∀ᵐ σ ∂μ, noiseMean ν (U * V) σ = noiseMean ν U σ * noiseMean ν V σ) :
    covariance U V (μ.prod ν) = covariance (noiseMean ν U) (noiseMean ν V) μ := by
  rw [covariance_eq_sub hU hV, covariance_eq_sub (noiseMean_memLp hU) (noiseMean_memLp hV),
    integral_prod _ (hU.integrable_mul hV), integral_prod _ (hU.integrable (by norm_num)),
    integral_prod _ (hV.integrable (by norm_num))]
  exact congrArg (fun a => a - (∫ σ, noiseMean ν U σ ∂μ) * ∫ σ, noiseMean ν V σ ∂μ)
    (integral_congr_ae (f := noiseMean ν (U * V)) (g := noiseMean ν U * noiseMean ν V) h)

/-- Transfer the multiplicative spin mixing estimate to observables of
the joint input, using only noise factorization and contraction in L¹. -/
theorem MixingBound.of_noiseMean (hD : 0 ≤ D)
    (hU : MemLp U 2 (μ.prod ν)) (hV : MemLp V 2 (μ.prod ν))
    (h : ∀ᵐ σ ∂μ, noiseMean ν (U * V) σ = noiseMean ν U σ * noiseMean ν V σ)
    (hm : MixingBound μ (noiseMean ν U) (noiseMean ν V) D) :
    MixingBound (μ.prod ν) U V D := by
  unfold MixingBound
  rw [covariance_noiseMean hU hV h]
  exact hm.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (integral_abs_noiseMean_le (hU.integrable (by norm_num))) hD)
    (integral_abs_noiseMean_le (hV.integrable (by norm_num)))
    (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg hD (integral_nonneg fun _ => abs_nonneg _)))

/-- In the separated-support application the two observables read
independent components of the input noise after freezing the spins. -/
theorem MixingBound.of_indep_noise (hD : 0 ≤ D)
    (hU : MemLp U 2 (μ.prod ν)) (hV : MemLp V 2 (μ.prod ν))
    (h : ∀ᵐ σ ∂μ, IndepFun (fun w => U (σ, w)) (fun w => V (σ, w)) ν)
    (hm : MixingBound μ (noiseMean ν U) (noiseMean ν V) D) :
    MixingBound (μ.prod ν) U V D := by
  refine MixingBound.of_noiseMean hD hU hV ?_ hm
  filter_upwards [h, (hU.integrable (by norm_num)).prod_right_ae,
    (hV.integrable (by norm_num)).prod_right_ae] with σ hi hu hv
  exact hi.integral_mul_eq_mul_integral hu.aestronglyMeasurable hv.aestronglyMeasurable

end UniqueCFT.Observation
end
