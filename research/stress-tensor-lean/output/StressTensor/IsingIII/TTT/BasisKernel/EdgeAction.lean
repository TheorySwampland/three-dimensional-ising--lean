module

public import StressTensor.IsingIII.TTT.BasisKernel.Edge

/-! Swapping the first two points reverses the displacement. Swapping
the outside points requires one common frame change for the longitudinal
reflection and the three transported polarizations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {u x y : Point 2}

theorem loop_swap₁₂ (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    loop x u y = loop u x y := by
  rw [loop_eq hux.symm hxy huy, loop_eq hux huy hxy, displacement, displacement, edge_rev]

/-- The product of the two reflections meeting at the middle insertion
carries all four matrix arguments to the frame with the ends swapped. -/
theorem swap_outer_frame (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    ∃ Q : Tensor, Q.transpose * Q = 1 ∧
      transform Q (loop u x y) = loop y x u ∧
      Q * inversionMatrix (u - y) = loop y x u ∧
      Q * inversionMatrix (x - y) = inversionMatrix (x - u) ∧
      Q * loop u x y = inversionMatrix (y - u) := by
  let Q := inversionMatrix (x - u) * inversionMatrix (x - y)
  have hu := sub_ne_zero.mpr hux.symm
  have hy := sub_ne_zero.mpr hxy
  have hQ : Q.transpose * Q = 1 := by
    unfold Q
    rw [transpose_mul, reflection_symm, reflection_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (inversionMatrix (x - u)), reflection_sq hu, one_mul, reflection_sq hy]
  have ha : Q * inversionMatrix (u - y) = loop y x u := by
    rw [edge_rev u y]
    rfl
  have hb : Q * inversionMatrix (x - y) = inversionMatrix (x - u) := by
    unfold Q
    rw [Matrix.mul_assoc, reflection_sq hy, Matrix.mul_one]
  have hc : Q * loop u x y = inversionMatrix (y - u) := by
    rw [loop, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, reflection_sq hu, one_mul, edge_rev]
  refine ⟨Q, hQ, ?_, ha, hb, hc⟩
  have he := congrArg Matrix.transpose ha
  rw [transpose_mul, reflection_symm, loop_eq hxy.symm huy.symm hux.symm, reflection_symm] at he
  rw [transform, hc, edge_rev y u, he, loop_eq hxy.symm huy.symm hux.symm]

end StressTensor.IsingIII.TTT.BasisKernel
end
