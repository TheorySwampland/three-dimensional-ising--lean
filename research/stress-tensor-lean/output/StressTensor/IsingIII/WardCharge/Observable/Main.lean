module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Definition
import StressTensor.IsingIII.WardCharge.Observable.Translation

/-! The weak translation identity in the original magnetic field law. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.WardCharge.Observable (translation_ward)

/-- Every direction has a single bounded local stress representative,
valid throughout the translation ball for all integrable observations. -/
theorem weak_translation_ward (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (r : ℝ) (hr : 0 < r) :
    TranslationWard μ T r := by
  have _ := hC
  exact translation_ward h ⟨hD,hF⟩ hT hr

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable
