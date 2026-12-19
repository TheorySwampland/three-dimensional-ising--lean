module

public import StressTensor.IsingIII.TTT.Wick.Spin.Frame

/-! Entrywise differentiation of the real-linear Pauli combination. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open UniqueCFT Filter
open scoped Topology

/-- The Pauli contraction commutes with differentiation along any
real three-dimensional path. -/
theorem gamma_slope {a : ℝ → Point 2} {v : Point 2} (h : HasDerivAt a v 0) :
    Slope (fun t => gamma (a t)) (gamma v) := by
  intro i j
  let L : Point 2 →ₗ[ℝ] ℂ :=
    { toFun := fun x => gamma x i j
      map_add' := fun x y => by rw [gamma_add, Matrix.add_apply]
      map_smul' := fun r x => by
        rw [gamma_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul] }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

end StressTensor.IsingIII.TTT.Wick.Spin
end
