module

public import StressTensor.IsingIII.Score.Laplace.Wick
import NonzeroQFT.Magnetization
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Laplace bounds from the even moment series. The estimate works
without any separate input on the odd moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped Topology

private theorem laplace_of_wick {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X : Ω → ℝ} {V : ℝ}
    (hw : UniqueCFT.HasWickMomentBound ρ X V) (hm : Measurable X)
    (hi : ∀ n : ℕ, Integrable (fun ω => X ω ^ (2 * n)) ρ) :
    Integrable (fun ω => Real.exp (X ω)) ρ ∧
      (∫ ω, Real.exp (X ω) ∂ρ) ≤ 2 * Real.exp (V / 2) := by
  have hc : (∫ ω, Real.cosh (X ω) ∂ρ) ≤ Real.exp (V / 2) := by
    refine hasSum_le hw.coefficient_le (hw.hasSum_cosh hi) ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ha := hw.integrable_exp_abs hm hi
  have hp : Integrable (fun ω => Real.exp (X ω)) ρ := by
    refine ha.mono' (Real.continuous_exp.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hn : Integrable (fun ω => Real.exp (-X ω)) ρ := by
    refine ha.mono' (Real.continuous_exp.measurable.comp hm.neg).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have hsum : (∫ ω, Real.exp (X ω) ∂ρ) + (∫ ω, Real.exp (-X ω) ∂ρ) =
      2 * ∫ ω, Real.cosh (X ω) ∂ρ := by
    rw [← integral_add hp hn, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Real.cosh_eq]
    linarith
  have hn₀ : 0 ≤ ∫ ω, Real.exp (-X ω) ∂ρ := integral_nonneg fun _ => (Real.exp_pos _).le
  exact ⟨hp, by linarith only [hsum, hn₀, hc]⟩

/-- Exponential integrability on the spin law with an explicit bound
at each positive spacing and for every choice of magnetic units. -/
theorem mesh_envelope_laplace (ν : CriticalState) (z : ℝ → NormalizationFactor) {a : ℝ}
    (ha : 0 < a) {f g : RealTest} (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hfg : ∀ x, |f x| ≤ g x) :
    Integrable (fun σ => Real.exp ((z a : ℝ) * rawMagnetization a σ f)) ν.val.toMeasure ∧
      (∫ σ, Real.exp ((z a : ℝ) * rawMagnetization a σ f) ∂ν.val.toMeasure) ≤
        2 * Real.exp ((∫ σ, ((z a : ℝ) * rawMagnetization a σ g) ^ 2 ∂ν.val.toMeasure) / 2) := by
  have hc : Continuous (fun σ : SpinConfiguration => (z a : ℝ) * rawMagnetization a σ f) :=
    continuous_const.mul ((continuous_eval_const _).comp (continuous_rawMagnetization ha))
  exact laplace_of_wick (mesh_envelope_wick ν z ha hg hfg) hc.measurable
    (fun n => (hc.pow _).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Exponential integrability and the envelope bound for the limiting law. -/
theorem envelope_laplace {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {f g : RealTest}
    (hg : HasCompactSupport (g : Point 2 → ℝ)) (hfg : ∀ x, |f x| ≤ g x) :
    Integrable (fun φ : TemperedField => Real.exp (φ f)) μ.toMeasure ∧
      (∫ φ : TemperedField, Real.exp (φ f) ∂μ.toMeasure) ≤
        2 * Real.exp ((∫ φ : TemperedField, (φ g) ^ 2 ∂μ.toMeasure) / 2) := by
  apply laplace_of_wick (envelope_wick h hg hfg) (continuous_eval_const _).measurable
  intro n
  simpa only [Fin.prod_const] using (h.1.2 (2 * n) (fun _ => f)).1

end StressTensor.IsingIII.Score
end
