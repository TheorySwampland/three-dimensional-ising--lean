module

public import StressTensor.IsingIII.Deformation.Variation.Expectation.Affine
import UniqueCFT.Conformal.VariationExpectation
import UniqueCFT.Observation.CellCovariance
import StressTensor.Ward.Contact
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact cylinder can be differentiated along a varying list of
tests once every magnetic evaluation is differentiable in mean square.
Only the finite-dimensional Lipschitz bound is used for the remainder. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n : ℕ}

private theorem l1_eval (h : IsMagneticCFTLimit ν z μ R Δ) (w : ℝ → Fin n → RealTest)
    (hw : ∀ i, Tendsto (fun r : ℝ => ∫ ψ : TemperedField, (ψ (w r i)) ^ 2 ∂μ.toMeasure)
      (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ∫ ψ : TemperedField, ‖fun i => ψ (w r i)‖ ∂μ.toMeasure)
      (𝓝[≠] 0) (𝓝 0) := by
  have hi := Ward.integrable_products h.1
  have he (i : Fin n) : Tendsto (fun r : ℝ =>
      ∫ ψ : TemperedField, ‖ψ (w r i)‖ ∂μ.toMeasure) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (hw i).sqrt
    rw [Real.sqrt_zero] at ht
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ ht
    intro r
    have hm := (memLp_two_iff_integrable_sq (hi.eval (w r i)).aestronglyMeasurable).mpr
      (hi.sq_eval _)
    simpa only [Real.norm_eq_abs] using UniqueCFT.Observation.integral_abs_le_of_sq hm
      (Real.sqrt_nonneg _) (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge
  have ht := tendsto_finsetSum Finset.univ (fun i _ => he i)
  rw [Finset.sum_const_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ ht
  intro r
  have hb (i : Fin n) (_ : i ∈ Finset.univ) := (hi.eval (w r i)).norm
  rw [← integral_finsetSum _ hb]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_finsetSum _ hb) (Eventually.of_forall fun ψ => ?_)
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    fun i => Finset.single_le_sum (f := fun j => ‖ψ (w r j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- Differentiation of a cylinder expectation along tests with a prescribed
mean-square derivative. No independence of the coordinates is used. -/
theorem differentiable_expectation (h : IsMagneticCFTLimit ν z μ R Δ)
    (u : ℝ → Fin n → RealTest) (g : Fin n → RealTest) (t : ℝ) (G : (Fin n → ℝ) → ℝ)
    (hs : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (hl : ∀ i, Tendsto (fun r : ℝ => ∫ ψ : TemperedField,
      (ψ (r⁻¹ • (u (t+r) i - u t i) - g i)) ^ 2 ∂μ.toMeasure) (𝓝[≠] 0) (𝓝 0)) :
    Integrable (fun ψ : TemperedField =>
      fderiv ℝ G (fun i => ψ (u t i)) (fun i => ψ (g i))) μ.toMeasure ∧
    HasDerivAt (fun s => ∫ ψ : TemperedField, G (fun i => ψ (u s i)) ∂μ.toMeasure)
      (∫ ψ : TemperedField, fderiv ℝ G (fun i => ψ (u t i)) (fun i => ψ (g i)) ∂μ.toMeasure) t := by
  obtain ⟨hi,hd⟩ := affine_expectation h (u t) g G hs hc
  refine ⟨hi,hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  let A (r : ℝ) (ψ : TemperedField) := fun i => ψ (u (t+r) i)
  let B (r : ℝ) (ψ : TemperedField) := (fun i => ψ (u t i)) + r • (fun i => ψ (g i))
  let w (r : ℝ) (i : Fin n) := r⁻¹ • (u (t+r) i - u t i) - g i
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have hr : Tendsto (fun r : ℝ => r⁻¹ • ((∫ ψ, G (A r ψ) ∂μ.toMeasure) -
      (∫ ψ, G (B r ψ) ∂μ.toMeasure))) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (l1_eval h w hl).const_mul (L : ℝ)
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    have hA : Continuous (A r) := continuous_pi fun i => continuous_eval_const (u (t+r) i)
    have hB : Continuous (B r) :=
      (continuous_pi fun i => continuous_eval_const (u t i)).add
        ((continuous_pi fun i => continuous_eval_const (g i)).const_smul r)
    have hw : Integrable (fun ψ : TemperedField => fun i => ψ (w r i)) μ.toMeasure :=
      Integrable.of_eval fun i => (Ward.integrable_products h.1).eval (w r i)
    rw [← integral_sub (integrable_cylinder hs.continuous hc hA)
      (integrable_cylinder hs.continuous hc hB), ← integral_smul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hw.norm.const_mul _) (Eventually.of_forall fun ψ => ?_)
    have he : r⁻¹ • (A r ψ - B r ψ) = fun i => ψ (w r i) := by
      funext i
      simp only [A, B, w, Pi.smul_apply, Pi.sub_apply,
        map_sub, map_smul, smul_eq_mul, sub_add_eq_sub_sub]
      rw [mul_sub, inv_mul_cancel_left₀ hr]
    rw [← he, norm_smul, norm_smul, mul_left_comm (L : ℝ)]
    exact mul_le_mul_of_nonneg_left (hL.norm_sub_le _ _) (norm_nonneg _)
  have ht := hr.add hd.tendsto_slope_zero
  rw [zero_add] at ht
  refine ht.congr fun r => ?_
  simp only [A, B, zero_add, zero_smul, add_zero, ← smul_add, sub_add_sub_cancel]

end StressTensor.IsingIII.Deformation.Variation
