module

public import NonzeroQFT.SpectralMultiplier
public import NonzeroQFT.SpectralYukawaConvolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Mul

/-! Cone-supported Fourier–Laplace transforms and the translation operator in spectral coordinates. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Complex translation of a finite scalar spectral measure. -/
def spectralTubeTransform (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) (z : Fin 3 → ℂ) : ℂ :=
  ∫ u, Complex.exp (spectralTubeExponent z u) ∂μ

theorem spectralTubeTransform_real (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    spectralTubeTransform μ ![(t : ℂ), (y 0 : ℝ), (y 1 : ℝ)] = spectralFourierLaplace μ t y := by
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  unfold spectralFourierLaplaceKernel spectralTubeExponent
  apply congrArg Complex.exp
  simp [spectralGenerator, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_spectralTubeTransform_le (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    (hμ : μ.support ⊆ coordinateSpectralCone) {z : Fin 3 → ℂ} (hz : 0 ≤ coordinateTubeMargin 0 z) :
    ‖spectralTubeTransform μ z‖ ≤ μ.real univ := by
  apply (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (one_mul _)
  filter_upwards [μ.support_mem_ae] with u hu
  exact spectralTubeExp_contracts hz ⟨u, hμ hu⟩

private theorem integral_boundedContinuousFunction_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X →ᵇ ℂ) :
    (L1.integralCLM' ℂ) (BoundedContinuousFunction.toLp 1 μ ℂ f) = ∫ x, f x ∂μ := by
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (BoundedContinuousFunction.coeFn_toLp 1 μ ℂ f)

theorem differentiableOn_spectralTubeTransform (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure μ] (hμ : μ.support ⊆ coordinateSpectralCone) :
    DifferentiableOn ℂ (spectralTubeTransform μ) {z | 0 < coordinateTubeMargin 0 z} := by
  let ν : Measure coordinateSpectralCone := μ.comap Subtype.val
  let L : (coordinateSpectralCone →ᵇ ℂ) →L[ℂ] ℂ :=
    (L1.integralCLM' ℂ).comp (BoundedContinuousFunction.toLp 1 ν ℂ)
  apply (L.differentiable.comp_differentiableOn differentiableOn_spectralTubeMultiplier).congr
  intro z hz
  change spectralTubeTransform μ z = (L1.integralCLM' ℂ) (BoundedContinuousFunction.toLp 1 ν ℂ _)
  rw [integral_boundedContinuousFunction_eq]
  simp_rw [spectralTubeMultiplier_apply hz.le]
  dsimp only [ν]
  rw [integral_subtype_comap isClosed_coordinateSpectralCone.measurableSet
      (fun u => Complex.exp (spectralTubeExponent z u)),
    Measure.restrict_eq_self_of_ae_mem (Filter.mem_of_superset μ.support_mem_ae hμ)]
  rfl

/-- Multiplication in the spectral L² space, linear in its bounded continuous symbol. -/
def spectralMultiplication (μ : Measure coordinateSpectralCone) [IsFiniteMeasure μ] :
    (coordinateSpectralCone →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2).comp (BoundedContinuousFunction.toLp ⊤ μ ℂ)

theorem spectralMultiplication_apply_ae (μ : Measure coordinateSpectralCone) [IsFiniteMeasure μ]
    (f : coordinateSpectralCone →ᵇ ℂ) (v : Lp ℂ 2 μ) :
    (spectralMultiplication μ f v : coordinateSpectralCone → ℂ) =ᵐ[μ] fun u => f u * v u := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      (BoundedContinuousFunction.toLp ⊤ μ ℂ f) v,
    BoundedContinuousFunction.coeFn_toLp ⊤ μ ℂ f] with u hu hv
  exact hu.trans (by rw [hv]; rfl)

theorem norm_spectralMultiplication_le (μ : Measure coordinateSpectralCone) [IsFiniteMeasure μ] :
    ‖spectralMultiplication μ‖ ≤ 1 := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have h₁ := ((ContinuousLinearMap.mul ℂ ℂ).norm_holderL_le (μ := μ) (p := ⊤) (q := 2) (r := 2)).trans
    (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have h₂ : ‖(BoundedContinuousFunction.toLp ⊤ μ ℂ : (coordinateSpectralCone →ᵇ ℂ) →L[ℂ] _)‖ ≤ 1 := by
    simpa using BoundedContinuousFunction.toLp_norm_le (E := ℂ) (𝕜 := ℂ) (p := ⊤) μ
  exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans h₁

/-- The translation operator in the spectral representation. -/
def spectralTubeOperator (μ : Measure coordinateSpectralCone) [IsFiniteMeasure μ] (z : Fin 3 → ℂ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := spectralMultiplication μ (spectralTubeMultiplier z)

theorem norm_spectralTubeOperator_le (μ : Measure coordinateSpectralCone) [IsFiniteMeasure μ]
    (z : Fin 3 → ℂ) : ‖spectralTubeOperator μ z‖ ≤ 1 :=
  ((spectralMultiplication μ).le_opNorm _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) (norm_spectralTubeMultiplier_le_one z)).trans
      (norm_spectralMultiplication_le μ)

theorem differentiableOn_spectralTubeOperator (μ : Measure coordinateSpectralCone) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (spectralTubeOperator μ) {z | 0 < coordinateTubeMargin 0 z} :=
  (spectralMultiplication μ).differentiable.comp_differentiableOn differentiableOn_spectralTubeMultiplier

end NonzeroQFT
end
