module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Definition
import StressTensor.IsingIII.TTT.Wick.Coefficient
import StressTensor.IsingIII.TTT.Realization
import StressTensor.IsingIII.TTT.Ward.Main

/-! The two Wick weights of the same Ising stress realization. Their
uniqueness follows from equality of separated three-point functions
alone. The dilation law determines their sum. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.TTT (admissible_of_stress)
open StressTensor.IsingIII.TTT.Wick (unique_expansion)

/-- Unique global decomposition with the Ward normalization of this
stress insertion. No polarization or position is fixed in the expansion. -/
theorem stress_wick_decomposition (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃! d : ℝ × ℝ, d.1 + d.2 = 32 * Real.pi ^ 2 * C / 3 ∧
      ∀ x y w : Point 2, x ≠ y → x ≠ w → y ≠ w → ∀ A B D : Tensor,
        ofMixed T.kernel ![x, y, w] ![A, B, D] =
          d.1 * scalarTriple x y w A B D + d.2 * majoranaTriple x y w A B D := by
  obtain ⟨d, hd, hu⟩ := unique_expansion (admissible_of_stress hT)
  have hw := (WardSum.stress_three_point_sum ν z μ R Δ h ℓ hD hF T C hC hT).2 d hd.coordinates
  exact ⟨d, ⟨hw, hd⟩, fun e he => hu e he.2⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition
