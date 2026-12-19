module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
import StressTensor.IsingIII.Strain.Main
import StressTensor.IsingIII.Score.Continuum
import StressTensor.IsingIII.Score.Lattice

/-! The quadratic Ward response cannot be represented at finite second
moment. The same finite magnetic tests prove the continuum obstruction
and force divergence on the entire positive lattice mesh. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability

open QFTInfra.Foundation MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII
open scoped Topology

private theorem unbounded_response {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}
    (h : IsMagneticCFTLimit ν z μ R Δ) (hv : IsCompactFamily v) (hn : v ≠ 0) :
    Score.UnboundedResponse μ Δ v := by
  obtain ⟨f, g, d, c, hc, hd, hfg, hf, hg, hfm, hgm, hpos, hw⟩ :=
    Strain.exists_windows h hv hn
  exact Score.unbounded_of_windows h hc hd (f := f) (g := g)
    ⟨hfg 0, hf, hfm⟩ ⟨hfg 1, hg, hgm⟩ hpos hw

/-- The response to a nonzero compact velocity is unbounded on centered
quadratic magnetic tests of bounded variance. -/
theorem no_square_integrable_response (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ¬ ∃ Y : TemperedField → ℝ, MemLp Y 2 μ.toMeasure ∧ (∫ φ, Y φ ∂μ.toMeasure) = 0 ∧
      ∀ f g : RealTest, IsCompactFamily ![f, g] →
        (∫ φ, Y φ * (φ f * φ g) ∂μ.toMeasure) = response μ Δ v f g :=
  (unbounded_response h hv hn).no_representative h

/-- Pairwise realization on the original spin space forces second moments
to tend to infinity, with no restriction on how the variables are built. -/
theorem tendsto_response_second_moment (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0)
    (Y : ℝ → SpinConfiguration → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), MemLp (Y a) 2 ν.val.toMeasure ∧
      (∫ σ, Y a σ ∂ν.val.toMeasure) = 0)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Y a σ * (((z a : ℝ) * rawMagnetization a σ f) *
        ((z a : ℝ) * rawMagnetization a σ g)) ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    Tendsto (fun a => ∫ σ, (Y a σ) ^ 2 ∂ν.val.toMeasure) (𝓝[>] 0) atTop :=
  (unbounded_response h hv hn).diverges h Y hY hw

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
