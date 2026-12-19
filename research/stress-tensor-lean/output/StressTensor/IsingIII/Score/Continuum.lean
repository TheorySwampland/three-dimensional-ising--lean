module

public import StressTensor.IsingIII.Score.Test
public import StressTensor.IsingIII.Score.Quadratic

/-! The finite quadratic tests rule out a centered square-integrable
representative on the original probability space of the magnetic field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}

theorem pair_memLp (h : IsMagneticCFTLimit ν z μ R Δ) (f g : RealTest) :
    MemLp (fun φ : TemperedField => φ f * φ g) 2 μ.toMeasure := by
  have hc : Continuous (fun φ : TemperedField => φ f * φ g) :=
    (continuous_eval_const f).mul (continuous_eval_const g)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simpa [Fin.prod_univ_four, sq, mul_assoc] using (h.1.2 4 ![f, g, f, g]).1

/-- Centering removes the constant part of the quadratic test. Its
covariance form is precisely the sum of the four-point differences. -/
theorem UnboundedResponse.no_representative (hu : UnboundedResponse μ Δ v)
    (h : IsMagneticCFTLimit ν z μ R Δ) :
    ¬ ∃ Y : TemperedField → ℝ, MemLp Y 2 μ.toMeasure ∧ (∫ φ, Y φ ∂μ.toMeasure) = 0 ∧
      ∀ f g : RealTest, IsCompactFamily ![f, g] →
        (∫ φ, Y φ * (φ f * φ g) ∂μ.toMeasure) = response μ Δ v f g := by
  rintro ⟨Y, hY, h0, hw⟩
  obtain ⟨m, F, G, α, hc, hl⟩ := hu (∫ φ, Y φ ^ 2 ∂μ.toMeasure)
    (integral_nonneg fun _ => sq_nonneg _)
  let X (i : Fin m) (φ : TemperedField) := φ (F i) * φ (G i)
  have hX (i : Fin m) : MemLp (X i) 2 μ.toMeasure := pair_memLp h _ _
  have he (i : Fin m) : (∫ φ, Y φ * X i φ ∂μ.toMeasure) =
      response μ Δ v (F i) (G i) := hw _ _ (hc i)
  have hg (i j : Fin m) :
      (∫ φ, X i φ * X j φ ∂μ.toMeasure) -
        (∫ φ, X i φ ∂μ.toMeasure) * (∫ φ, X j φ ∂μ.toMeasure) =
        gram μ (F i) (G i) (F j) (G j) := by
    simp [gram, X, mixedMoment, Fin.prod_univ_four, Fin.prod_univ_two, mul_assoc]
  have hs := family_cs μ.toMeasure Y hY h0 X hX α
  simp only [he, hg] at hs
  exact hl.not_ge hs

end StressTensor.IsingIII.Score
end
