module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Definition
import StressTensor.IsingIII.TTT.Realization
import StressTensor.IsingIII.TTT.Reconstruction

/-! Two collinear readings determine the entire separated three-stress
kernel, with coefficients independent of the admissible realization. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.TTT

theorem three_point_reconstruction (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    IsAdmissible (ofMixed T.kernel) ∧
    ∀ x : Config 2 3, Function.Injective x → ∀ A : Fin 3 → Tensor,
      ∃ a b : ℝ, ∀ K : Kernel, IsAdmissible K →
        K x A = a * axial K longitudinal longitudinal longitudinal +
          b * axial K transverse longitudinal transverse := by
  -- The realization supplies the kinematic data, without any use of positivity.
  have _ := h
  have _ := hD
  have _ := hF
  have _ := hC
  exact ⟨admissible_of_stress hT, reconstruction⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
