module

public import StressTensor.IsingIII.DoubleCone.Basic

/-! The normalized double-cone differential is a reflection in a
spacelike normal followed by a spatial reflection. Both preserve
the Minkowski quadratic form. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {z : Point 2}

theorem square_coordinates (v : Point 2) :
    Minkowski.square v = -(v 0 ^ 2) + v 1 ^ 2 + v 2 ^ 2 := by
  rw [Minkowski.square, dotProduct, Fin.sum_univ_three]
  norm_num [Minkowski.metric, mulVec_diagonal]
  ring

theorem square_rho (v : Point 2) : Minkowski.square (rho v) = Minkowski.square v := by
  simp [square_coordinates, rho]

/-- The projection factor for a Lorentzian reflection normal to z minus
the first spatial unit vector. -/
def reflectionFactor (z v : Point 2) : ℝ :=
  2 * (-(z 0 * v 0) + (z 1 - 1) * v 1 + z 2 * v 2) / d z

theorem L_reflection (z v : Point 2) :
    (L z).mulVec v = rho (v - reflectionFactor z v • (![z 0, z 1 - 1, z 2] : Point 2)) := by
  funext i
  fin_cases i <;> norm_num [L, rho, reflectionFactor, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem square_step (z v : Point 2) (r : ℝ) :
    Minkowski.square (v - r • (![z 0, z 1 - 1, z 2] : Point 2)) =
      Minkowski.square v +
        r * (r * d z - 2 * (-(z 0 * v 0) + (z 1 - 1) * v 1 + z 2 * v 2)) := by
  simp only [square_coordinates, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

theorem L_square (hz : 0 < d z) (v : Point 2) :
    Minkowski.square ((L z).mulVec v) = Minkowski.square v := by
  rw [L_reflection, square_rho, square_step, reflectionFactor, div_mul_cancel₀ _ hz.ne',
    sub_self, mul_zero, add_zero]

theorem LInv_reflection (z v : Point 2) :
    (LInv z).mulVec v = rho ((L (rho z)).mulVec (rho v)) := by
  funext i
  fin_cases i <;> norm_num [LInv, rho, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem LInv_square (hz : 0 < dInv z) (v : Point 2) :
    Minkowski.square ((LInv z).mulVec v) = Minkowski.square v := by
  have hp : 0 < d (rho z) := by simpa [d, dInv, rho] using hz
  rw [LInv_reflection, square_rho, L_square hp, square_rho]

end StressTensor.IsingIII.DoubleCone
end
