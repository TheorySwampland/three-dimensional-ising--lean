module

public import StressTensor.IsingIII.TTT.Velocity
public import StressTensor.IsingIII.TTT.Product
public import StressTensor.IsingIII.TTT.Divergence

/-! The divergence equation at the finite midpoint, written in terms
of the two opposite endpoint velocities. The longitudinal contribution
vanishes because the normalized axial value is locally constant. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

theorem transverse_derivative (h : IsAdmissible K) {d : Fin 3} (hd : d ≠ 2)
    (A B C : Tensor) :
    deriv (fun t : ℝ => reduced K (-pole) (t • (Pi.single d 1 : Point 2)) pole A B C) 0 =
      axial K (velocity d A) B C - axial K A B (velocity d C) := by
  have he := axial_derivative h (P := fun t => transform (spin d t) A)
    (R := fun t => transform (spin d t).transpose C) (left_derivative d A) (right_derivative d C) B
  have hd' := he.congr_of_eventuallyEq (track_transverse h hd A B C)
  simpa only [spin_zero, transpose_one, transform_id, axial_neg₃ h, sub_eq_add_neg] using hd'.deriv

theorem longitudinal_derivative (h : IsAdmissible K) (A B C : Tensor) :
    deriv (fun t : ℝ => reduced K (-pole) (t • pole) pole A B C) 0 = 0 :=
  ((hasDerivAt_const (0 : ℝ) (axial K A B C)).congr_of_eventuallyEq
    (track_longitudinal h A B C)).deriv

/-- Finite midpoint form of conservation in the middle index. -/
theorem axial_conservation (h : IsAdmissible K) (A C : Tensor) (b : Fin 3) :
    axial K (velocity 0 A) (single 0 b 1) C - axial K A (single 0 b 1) (velocity 0 C) +
    (axial K (velocity 1 A) (single 1 b 1) C - axial K A (single 1 b 1) (velocity 1 C)) = 0 := by
  have he := reduced_conservation h A C b
  rw [Fin.sum_univ_three, transverse_derivative h (by decide : (0 : Fin 3) ≠ 2),
    transverse_derivative h (by decide : (1 : Fin 3) ≠ 2),
    show (Pi.single 2 1 : Point 2) = pole from rfl, longitudinal_derivative h, add_zero] at he
  exact he

end StressTensor.IsingIII.TTT
end
