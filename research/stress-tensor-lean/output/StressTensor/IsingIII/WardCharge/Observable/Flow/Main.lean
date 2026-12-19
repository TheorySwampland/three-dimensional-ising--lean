module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow.Definition
import StressTensor.IsingIII.WardCharge.Observable.Flow.Realization

/-! The local conformal Ward identity for integrable magnetic observations. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.WardCharge.Observable.Flow (conformal_ward)

/-- One local stress observable generates the weak action throughout the
short conformal flow for all integrable inner and outer observations. -/
theorem weak_conformal_ward (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (r : ℝ) (hr : 0 < r) :
    ConformalWard μ Δ T r := by
  exact conformal_ward h ⟨hD,hF⟩ hC hT hr

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow
