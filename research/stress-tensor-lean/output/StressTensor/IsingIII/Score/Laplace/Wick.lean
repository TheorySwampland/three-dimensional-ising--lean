module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import UniqueCFT.Field.MomentDeterminationBound
import UniqueCFT.Field.MomentDeterminationMesh
import IsingI.Comparison
import NonzeroQFT.Magnetization

/-! Wick bounds for a signed magnetic test dominated by a compact envelope.
Scaling both tests by the same factor removes the auxiliary normalization
before passing to the full magnetic limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped Topology

/-- Wick domination on the original spin probability space, in the chosen
magnetic units at any positive mesh. -/
theorem mesh_envelope_wick (ν : CriticalState) (z : ℝ → NormalizationFactor) {a : ℝ}
    (ha : 0 < a) {f g : RealTest} (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hfg : ∀ x, |f x| ≤ g x) :
    UniqueCFT.HasWickMomentBound ν.val.toMeasure
      (fun σ => (z a : ℝ) * rawMagnetization a σ f)
      (∫ σ, ((z a : ℝ) * rawMagnetization a σ g) ^ 2 ∂ν.val.toMeasure) := by
  let p := IsingI.selectionTest
  have hp : 0 < normalization ν p a := IsingI.selectionTest_normalization_pos ν ha
  let c := (z a : ℝ) * normalization ν p a
  have hc : 0 < c := mul_pos (z a).property hp
  have hgc : HasCompactSupport (⇑(c • g)) := hg.smul_left (f := fun _ => c)
  have hdom (x : Point 2) : |(c • f) x| ≤ (c • g) x := by
    simp only [smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hfg x) hc.le
  have hw := UniqueCFT.wick_moment_bound_of_convergence (ν := ν)
    (UniqueCFT.mixed_moments_constant ν p ha) (fun _ => ha) hgc hdom
  have hm : Continuous (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).comp (continuous_rawMagnetization ha)
  have he (u : RealTest) (n : ℕ) :
      (∫ φ : TemperedField, (φ (c • u)) ^ n ∂(normalizedFieldLaw ν p a).toMeasure) =
      ∫ σ, ((z a : ℝ) * rawMagnetization a σ u) ^ n ∂ν.val.toMeasure := by
    have ht : Continuous (fun φ : TemperedField => (φ (c • u)) ^ n) :=
      (continuous_eval_const _).pow _
    rw [normalizedFieldLaw, ProbabilityMeasure.toMeasure_map,
      integral_map hm.measurable.aemeasurable ht.measurable.aestronglyMeasurable]
    simp only [map_smul, normalizedMagnetization, smul_apply, smul_eq_mul, c,
      ← mul_assoc, mul_inv_cancel_right₀ hp.ne']
  intro n
  simpa only [he] using hw n

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

private theorem mesh_power_limit (h : IsMagneticCFTLimit ν z μ R Δ) (f : RealTest) (n : ℕ) :
    Tendsto (fun a => ∫ σ, ((z a : ℝ) * rawMagnetization a σ f) ^ n ∂ν.val.toMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ φ : TemperedField, (φ f) ^ n ∂μ.toMeasure)) := by
  have ht := (h.1.2 n (fun _ => f)).2.2
  simp only [id_eq, mixedMoment, Fin.prod_const, rescaledFieldLaw,
    ProbabilityMeasure.toMeasure_map] at ht
  refine ht.congr' ?_
  filter_upwards [h.1.1.1] with a ha
  change IsMagnetizationAtMesh a at ha
  have hc : Continuous (fun φ : TemperedField => (φ f) ^ n) :=
    (continuous_eval_const _).pow _
  rw [integral_map (ha.measurable_smul _).aemeasurable hc.measurable.aestronglyMeasurable]
  simp only [smul_apply, smul_eq_mul]

/-- The same compact envelope controls all even powers of the limiting
field, with its own second moment as variance parameter. -/
theorem envelope_wick (h : IsMagneticCFTLimit ν z μ R Δ) {f g : RealTest}
    (hg : HasCompactSupport (g : Point 2 → ℝ)) (hfg : ∀ x, |f x| ≤ g x) :
    UniqueCFT.HasWickMomentBound μ.toMeasure (fun φ => φ f)
      (∫ φ : TemperedField, (φ g) ^ 2 ∂μ.toMeasure) := by
  intro n
  apply le_of_tendsto_of_tendsto (mesh_power_limit h f (2 * n))
    (((mesh_power_limit h g 2).pow n).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact mesh_envelope_wick ν z ha hg hfg n

end StressTensor.IsingIII.Score
end
