module

public import StressTensor.IsingIII.Deformation.Variation.Main
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation

open MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped ContDiff

/-- Even the integrable Ward responses on compactly supported smooth
cylinders of sup norm at most one have no common signed measure.
This uses the cylinder test class, beyond the two-field moment identities. -/
theorem no_signed_measure (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ¬ ∃ ρ : SignedMeasure TemperedField,
      ∀ (n : ℕ) (f : Fin n → RealTest) (G : (Fin n → ℝ) → ℝ),
        IsCompactFamily f → ContDiff ℝ ∞ G → HasCompactSupport G → (∀ x, |G x| ≤ 1) →
        Integrable (fun ψ : TemperedField =>
          fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i)))) μ.toMeasure →
        (∫ ψ : TemperedField,
          fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i))) ∂μ.toMeasure) =
        ∫ᵛ ψ : TemperedField, G (fun i => ψ (f i)) ∂•ρ := by
  rintro ⟨ρ,hρ⟩
  have : IsFiniteMeasure ρ.variation := by
    rw [← ρ.totalVariation_eq_variation]
    infer_instance
  let B := ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ
  obtain ⟨n,f,G,hf,hG,hc,hb,hi,hl⟩ :=
    unbounded_cylindrical_response ν z μ R Δ h v hv hn (1 * ‖B‖ * ρ.variation.real Set.univ)
  rw [hρ n f G hf hG hc hb hi, ← Real.norm_eq_abs] at hl
  exact hl.not_ge (VectorMeasure.norm_integral_le_of_norm_le_const (B := B)
    (μ := ρ) (f := fun ψ => G (fun i => ψ (f i))) (Filter.Eventually.of_forall fun ψ => by
      rw [Real.norm_eq_abs]
      exact hb _))

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation
