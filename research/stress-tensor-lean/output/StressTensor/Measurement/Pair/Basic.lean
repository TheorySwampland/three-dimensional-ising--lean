module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Measurement
public import StressTensor.Template

/-! The diagonal polarization used in both ordinary four-spin measurements. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The diagonal matrix with entries 1, −1, 0. -/
def shear : Tensor := Matrix.single 0 0 1 - Matrix.single 1 1 1

theorem shear_contract (A : Tensor) : contract shear A = A 0 0 - A 1 1 := by
  rw [shear, contract_sub_left, contract_single, contract_single, one_mul, one_mul]

/-- The stress contraction eliminates the average bond at each site,
before any expectation, leaving the same signed factor for both readings. -/
theorem shear_lattice (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) :
    contract shear (latticeTensor ℓ σ x) = -(bondDifference σ x) / ℓ.1 := by
  rw [shear_contract]
  simp only [latticeTensor, Matrix.of_apply, ite_true, bondDifference]
  ring

theorem shear_symmetric : shear.IsSymm := by
  show shear.transpose = shear
  simp [shear]

theorem shear_trace : shear.trace = 0 := by
  norm_num [shear, Matrix.trace, Fin.sum_univ_three, Matrix.single_apply]

theorem shear_norm : contract shear shear = 2 := by
  rw [shear_contract]
  norm_num [shear, Matrix.single_apply]

end StressTensor.Measurement
end
