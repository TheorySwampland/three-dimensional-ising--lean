module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.Reduction
import StressTensor.Measurement.Pair

/-! The calibration, stress coefficient and all separated values are intrinsic
to the magnetic witness. No values at collisions are compared. -/

@[expose] public section
namespace StressTensor.IsingIII.Moving

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C D : ℝ} {ℓ r : ℝ × ℝ} {T U : StressInsertion}

/-- After identifying the units, the same shear sequence reads both
coefficients, and nearest-site sampling identifies every separated moment. -/
theorem identity_of_stress (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hr : 0 < r.1 ∧ 0 < r.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hU : IsStressEnergyTensor ν z μ Δ r U D) :
    ℓ = r ∧ C = D ∧ ∀ {k m : ℕ} (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
      ∀ A, T.kernel k m x y A = U.kernel k m x y A := by
  obtain rfl := unique_calibration h hℓ hr hT hU
  refine ⟨rfl, ?_, fun _ _ hs A => kernel_eq hT.separatedLimit hU.separatedLimit hs A⟩
  exact mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique
    (Measurement.shear_limit hT.stressTwoPoint) (Measurement.shear_limit hU.stressTwoPoint))

end StressTensor.IsingIII.Moving
