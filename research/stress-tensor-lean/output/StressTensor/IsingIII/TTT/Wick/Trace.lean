module

public import StressTensor.IsingIII.TTT.Wick.Transport.Basic

/-! Cyclic contraction of frame changes. This step only requires
associativity and a cyclic reading. In particular the spinor entries
do not have to commute. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

section
variable {M : Type*} [Semigroup M] (t : M → ℝ) (ht : ∀ a b, t (a * b) = t (b * a))
include ht

theorem cycle_pair (A B L N X X' Y Y' : M) :
    t (A * (X * L * Y') * B * (Y * N * X')) = t ((X' * A * X) * L * (Y' * B * Y) * N) := by
  rw [← mul_assoc _ (Y * N) X', ht]
  simp only [mul_assoc]

theorem cycle_triangle (A B C L M' N X X' Y Y' Z Z' : M) :
    t (A * (X * L * Y') * B * (Y * M' * Z') * C * (Z * N * X')) =
      t ((X' * A * X) * L * (Y' * B * Y) * M' * (Z' * C * Z) * N) := by
  rw [← mul_assoc _ (Z * N) X', ht]
  simp only [mul_assoc]

end

end StressTensor.IsingIII.TTT.Wick
end
