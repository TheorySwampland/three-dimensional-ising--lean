module

public import StressTensor.IsingIII.TTT.BasisKernel.Profile
public import StressTensor.IsingIII.TTT.BasisKernel.Balance

/-! The two transverse test variations supply exactly the opposite of
the radial derivative, column by column at the unit pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

/-- Every choice of axial readings gives zero profile divergence at the
reference pole, with no constraints on the two remaining polarizations. -/
theorem profile_pole (p q : ℝ) (A C : Tensor) (b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun z => profile p q A C z (single d b 1))
      pole (Pi.single d 1)) = 0 := by
  rw [Fin.sum_univ_three, profile_transverse p q (by decide : (0 : Fin 3) ≠ 2),
    profile_transverse p q (by decide : (1 : Fin 3) ≠ 2),
    show (Pi.single 2 1 : Point 2) = pole from rfl, profile_longitudinal]
  linarith only [balance p q A (transform (inversionMatrix pole) C) b,
    evaluate_middle_sum p q A (transform (inversionMatrix pole) C) b]

end StressTensor.IsingIII.TTT.BasisKernel
end
