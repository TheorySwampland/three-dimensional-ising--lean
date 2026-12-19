module

public import StressTensor.IsingIII.Covariance.Subtraction
import StressTensor.Agreement.Cell
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Lattice planes at fixed third coordinate. Rescaling by the height
gives both a moving two-point limit and a summable transverse profile. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Slice

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {A D : Tensor}

/-- Third-axis displacement with a two-dimensional transverse index. -/
def planeSite (n : ℕ) (p : ℤ × ℤ) : Site := ![p.1, p.2, (n : ℤ)]

theorem planeSite_injective (n : ℕ) : Function.Injective (planeSite n) := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem summable_plane (ht : HasStressTwoPoint ν z ℓ C K) (A D : Tensor) (n : ℕ) :
    Summable (fun p => |latticeCovariance ν ℓ A D (planeSite n p)|) :=
  (summable_abs ht A D).comp_injective (planeSite_injective n)

/-- The plane at physical height one. -/
def liftPoint (p : ℝ × ℝ) : Point 2 := ![p.1, p.2, 1]

theorem liftPoint_ne (p : ℝ × ℝ) : liftPoint p ≠ 0 := fun h => one_ne_zero (congrFun h 2)

theorem liftPoint_bound (p : ℝ × ℝ) : 1 + ‖p‖ ≤ 2 * ‖liftPoint p‖ := by
  have h₁ : 1 ≤ ‖liftPoint p‖ := by simpa [liftPoint] using norm_le_pi_norm (liftPoint p) 2
  rw [two_mul, Prod.norm_def]
  exact add_le_add h₁ (max_le (norm_le_pi_norm (liftPoint p) 0) (norm_le_pi_norm (liftPoint p) 1))

def sampledPlane (g : Site → ℝ) (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  g (roundSite a (liftPoint p)) / a ^ 6

theorem tendsto_sampledPlane (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) (p : ℝ × ℝ) :
    Tendsto (fun n : ℕ => sampledPlane (latticeCovariance ν ℓ A D) (n : ℝ)⁻¹ p) atTop
      (𝓝 (C / radius (liftPoint p) ^ 6 * contract A (transform (inversionMatrix (liftPoint p)) D))) := by
  have hm : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h := tendsto_scaledSample ht hA htA hD htD (continuous_const (y := (1 : ℝ))) (liftPoint_ne p)
  simpa only [Function.comp_def, scaledSample, sampledPlane, mul_one] using h.comp hm

/-- The rescaled inverse sixth power is integrable in the two transverse
coordinates. The displacement stays at least one unit from the origin. -/
theorem integrable_tail : Integrable (fun p : ℝ × ℝ => ((1 + ‖p‖) ^ 6)⁻¹) volume := by
  have hd : (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 6 := by norm_num [Module.finrank_prod]
  have he (p : ℝ × ℝ) : (1 + ‖p‖) ^ (-(6 : ℝ)) = ((1 + ‖p‖) ^ 6)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  rw [Measure.volume_eq_prod]
  simpa only [he] using
    (integrable_one_add_norm (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) hd)

theorem sampledPlane_bound {g : Site → ℝ} {B a : ℝ} (hB : 0 < B)
    (hg : ∀ x, |g x| ≤ B / (1 + radius (latticePoint 1 x)) ^ 6)
    (ha : 0 < a) (p : ℝ × ℝ) :
    ‖sampledPlane g a p‖ ≤ (B * 2 ^ 6) * ((1 + ‖p‖) ^ 6)⁻¹ := by
  let x := liftPoint p
  let y := roundSite a x
  have hd : ‖latticePoint a y - x‖ ≤ a / 2 :=
    (norm_fst_le _).trans (Agreement.locate_bound (m := 0) ha (x, 0))
  have hb : 1 + ‖p‖ ≤ 2 * (a * (1 + radius (latticePoint 1 y))) := by
    have h := norm_le_norm_sub_add x (latticePoint a y)
    rw [norm_sub_rev] at h
    have hr := UniqueCFT.norm_le_euclidean_radius (latticePoint a y)
    rw [lattice_radius ha] at hr
    refine (liftPoint_bound p).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    change ‖x‖ ≤ _
    linarith only [h, hr, hd, ha]
  have hs : 0 ≤ radius (latticePoint 1 y) := Real.sqrt_nonneg _
  rw [sampledPlane, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ha _)]
  refine (div_le_div_of_nonneg_right (hg y) (pow_nonneg ha.le 6)).trans ?_
  rw [← div_mul_eq_div_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h₆ := pow_le_pow_left₀ (by positivity) hb 6
  rw [mul_pow, mul_pow, mul_comm (a ^ 6)] at h₆
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₆ hB.le

end StressTensor.IsingIII.Covariance.Slice
end
