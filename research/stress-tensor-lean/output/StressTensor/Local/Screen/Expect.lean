module

public import StressTensor.Local.Screen.Thermodynamic
public import UniqueCFT.Lattice.Signed.Pattern

/-! Pointwise normalized posterior readings are continuous in the report
at every finite spin support, and every pattern has positive mass. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open MeasureTheory QFTModel.Ising3D UniqueCFT
open UniqueCFT.Mixing UniqueCFT.Observation
open UniqueCFT.Entropy (Pattern readPattern)
open UniqueCFT.Transfer (atom record integral_record)

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)

/-- Normalized posterior mean under the infinite critical prior. -/
def expect (y : Affine.Space D) (F : SpinConfiguration → ℝ) : ℝ :=
  (∫ σ, F σ * likelihood D b y σ ∂ν.val.toMeasure) /
    (∫ σ, likelihood D b y σ ∂ν.val.toMeasure)

theorem likelihood_density (y : Affine.Space D) :
    (∫ σ, likelihood D b y σ ∂ν.val.toMeasure) =
      Mixture.density (Affine.prior ν D) (Affine.signal D b) y :=
  integral_likelihood ν D b y

theorem integral_likelihood_pos (y : Affine.Space D) :
    0 < ∫ σ, likelihood D b y σ ∂ν.val.toMeasure := by
  rw [likelihood_density]
  exact Mixture.density_pos _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D) y

theorem expect_nonneg (y : Affine.Space D) {F : SpinConfiguration → ℝ} (hF : ∀ σ, 0 ≤ F σ) :
    0 ≤ expect ν D b y F :=
  div_nonneg (integral_nonneg fun σ => mul_nonneg (hF σ) (Gaussian.kernel_pos _ _).le)
    (integral_likelihood_pos ν D b y).le

theorem expect_one (y : Affine.Space D) : expect ν D b y (fun _ => 1) = 1 := by
  simp only [expect, one_mul, div_self (integral_likelihood_pos ν D b y).ne']

variable {I : Finset Site} {F : SpinConfiguration → ℝ}

theorem continuous_expect (hF : SpinLocal I F) :
    Continuous (fun y => expect ν D b y F) := by
  have hs : Transfer.Reads (I ∪ D) (Affine.rawSignal D b) :=
    (Affine.signal_reads D b).mono Finset.subset_union_right
  have hf : Transfer.Reads (I ∪ D) F := hF.mono Finset.subset_union_left
  have he (y : Affine.Space D) : (∫ σ, F σ * likelihood D b y σ ∂ν.val.toMeasure) =
      ∑ w : Pattern (I ∪ D), atom ν _ w *
        (record F w * Gaussian.kernel (record (Affine.rawSignal D b) w) y) := by
    simpa only [hf.record_eq, hs.record_eq, likelihood] using!
      integral_record ν (I ∪ D) (fun w =>
        record F w * Gaussian.kernel (record (Affine.rawSignal D b) w) y)
  simp only [expect, he, likelihood_density]
  refine Continuous.div (continuous_finsetSum _ fun w _ =>
    continuous_const.mul (continuous_const.mul (Gaussian.continuous_kernel _)))
    (Mixture.continuous_density _ _) ?_
  exact fun y => (Mixture.density_pos _ _ (Affine.prior_nonneg ν D)
    (Affine.prior_total ν D) y).ne'

theorem expect_pattern_pos (y : Affine.Space D) (w : Pattern I) :
    0 < expect ν D b y (patternInd w) := by
  apply div_pos _ (integral_likelihood_pos ν D b y)
  have h : SpinLocal (I ∪ D) (fun σ => patternInd w σ * likelihood D b y σ) :=
    ((patternInd_local w).mono Finset.subset_union_left).mul
      ((likelihood_local D b y).mono Finset.subset_union_right)
  have hp := (integral_pos_iff_support_of_nonneg (patternInd_nonneg w)
    ((patternInd_local w).integrable ν.val)).mp
      ((patternInd_mean ν w).symm ▸ Report.pattern_positive ν w)
  refine (integral_pos_iff_support_of_nonneg (fun σ =>
    mul_nonneg (patternInd_nonneg w σ) (Gaussian.kernel_pos _ _).le)
    (h.integrable ν.val)).mpr (hp.trans_le (measure_mono ?_))
  exact fun σ hσ => mul_ne_zero hσ (Gaussian.kernel_pos _ _).ne'

end StressTensor.Local.Screen
end
