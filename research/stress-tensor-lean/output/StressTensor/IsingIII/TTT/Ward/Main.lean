module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.WardSum.Definition
import StressTensor.IsingIII.TTT.Ward.Sum

/-! The normalized stress coordinates and the two-point coefficient are
read from one realization of the same magnetic scaling limit. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.WardSum

open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.TTT StressTensor.IsingIII.TTT.Ward

/-- The two numerical columns give unique coordinates. Their sum is fixed
by the dilation charge of the stress insertion in the same kernel. -/
theorem stress_three_point_sum (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    (∃! d : ℝ × ℝ, HasCoordinates (ofMixed T.kernel) d) ∧
    ∀ d : ℝ × ℝ, HasCoordinates (ofMixed T.kernel) d →
      d.1 + d.2 = 32 * Real.pi ^ 2 * C / 3 :=
  ⟨coordinates_unique _, fun _ hd =>
    sum_of_charge (admissible_of_stress hT) (charge_of_stress h hD hF hC hT) hd⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.WardSum
