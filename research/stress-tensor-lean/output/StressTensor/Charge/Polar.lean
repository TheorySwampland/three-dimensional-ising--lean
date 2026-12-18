module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The annular flux of a smooth cutoff in the three physical coordinates.
The space of tests uses the sup norm. The radial integral uses the Euclidean norm
after a volume-preserving change of coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open MeasureTheory Set QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

/-- Spherical integration with the physical radius of the magnetic kernels. -/
theorem radial_integral (f : ℝ → ℝ) :
    (∫ u : Point 2, f (radius u)) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have hr (u : Point 2) : radius u = ‖WithLp.toLp 2 u‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp_rw [hr]
  rw [(PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun u => f ‖u‖),
    integral_fun_norm_addHaar volume f]
  norm_num [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3),
    smul_eq_mul, nsmul_eq_mul]
  ring

variable {χ : ℝ → ℝ}

private theorem cutoff_integral (hs : ContDiff ℝ ∞ χ) (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0) :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * (2 * deriv χ (r ^ 2) / r)) = -χ 0 := by
  let F : ℝ → ℝ := fun r => χ (r ^ 2)
  have hc : ContDiff ℝ 1 F := (hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
    (contDiff_id.pow 2)
  have hk : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    intro r hr
    by_contra he
    apply hr
    apply ho
    rw [abs_of_nonneg (sq_nonneg _)]
    simp only [mem_Icc, not_and_or, not_le] at he
    rcases he with h | h <;> nlinarith
  have hd (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ 2 * (2 * deriv χ (r ^ 2) / r) = deriv F r := by
    change 0 < r at hr
    have hχ := hs.differentiable (by simp) (r ^ 2)
    have he := hχ.hasDerivAt.comp (h := fun t : ℝ => t ^ 2) r (hasDerivAt_pow 2 r)
    rw [show deriv F r = _ from he.deriv]
    norm_num
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hd, hk.integral_Ioi_deriv_eq hc]
  simp [F]

/-- Unit translation charge measured by a cutoff in squared radius. -/
theorem polar (hs : ContDiff ℝ ∞ χ) (hi : ∀ r : ℝ, |r| ≤ 1 → χ r = 1)
    (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0) :
    (∫ u : Point 2, 2 * deriv χ (radius u ^ 2) / radius u) = -(4 * Real.pi) := by
  rw [radial_integral (fun r => 2 * deriv χ (r ^ 2) / r), cutoff_integral hs ho,
    hi 0 (by simp), mul_neg_one]

theorem polar_integrable (hs : ContDiff ℝ ∞ χ) (hi : ∀ r : ℝ, |r| ≤ 1 → χ r = 1)
    (ho : ∀ r : ℝ, 4 ≤ |r| → χ r = 0) :
    Integrable (fun u : Point 2 => 2 * deriv χ (radius u ^ 2) / radius u) volume := by
  by_contra h
  have he := polar hs hi ho
  rw [integral_undef h] at he
  linarith [Real.pi_pos]

end StressTensor.Charge
end
