module

public import StressTensor.Measurement.Pair
public import StressTensor.IsingIII.Covariance.Projection.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The shear and normal bond polarizations relative to the third axis.
The transverse traceless pairing retains the shear and kills the normal mode. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Slice

open Matrix QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Measurement (shear shear_symmetric shear_trace shear_norm)

/-- The symmetric traceless normal polarization about the third axis. -/
def normal : Tensor := diagonal ![-(1 / 2), -(1 / 2), 1]

/-- Third-direction bond minus the mean of the two transverse bonds. -/
def normalBond (σ : SpinConfiguration) (x : Site) : ℝ :=
  bond σ x 2 - (bond σ x 0 + bond σ x 1) / 2

theorem normal_symmetric : normal.IsSymm := diagonal_transpose _

theorem normal_trace : normal.trace = 0 := by
  norm_num [normal, Matrix.trace, Fin.sum_univ_three]

theorem normal_contract (A : Tensor) :
    contract normal A = A 2 2 - (A 0 0 + A 1 1) / 2 := by
  norm_num [contract, normal, diagonal_apply, Fin.sum_univ_three]
  ring

/-- The isotropic bond average cancels before taking any expectation. -/
theorem normal_lattice (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) :
    contract normal (latticeTensor ℓ σ x) = -(normalBond σ x) / ℓ.1 := by
  rw [normal_contract]
  simp only [latticeTensor, Matrix.of_apply, ite_true, normalBond]
  ring

theorem shear_pair : contract shear (tt (Pi.single 2 1) shear) = 2 := by
  have hv : shear *ᵥ (Pi.single 2 1 : Point 2) = 0 := by
    rw [mulVec_single_one]
    funext i
    change shear i 2 = 0
    norm_num [shear, Matrix.single_apply]
  rw [tt_fixed shear_symmetric shear_trace hv, shear_norm]

theorem normal_pair : contract normal (tt (Pi.single 2 1) normal) = 0 := by
  have hk : (Pi.single 2 1 : Point 2) ≠ 0 := by
    intro h
    have he := congrFun h 2
    simp at he
  have ht := tt_trace hk normal
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  have hv := tt_transverse (Pi.single 2 1) normal
  rw [mulVec_single_one] at hv
  have he : tt (Pi.single 2 1) normal 2 2 = 0 := congrFun hv 2
  rw [normal_contract]
  linarith only [ht, he]

end StressTensor.IsingIII.Covariance.Slice
end
