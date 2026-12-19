module

public import StressTensor.IsingIII.TTT.Wick.Axis.SpanCycle
public import StressTensor.IsingIII.TTT.Wick.Axis.Target
public import StressTensor.IsingIII.TTT.Wick.Axis.Scalar
public import StressTensor.IsingIII.TTT.Wick.Axis.Spin

/-! Every matrix polarization reduces to five trace-free components.
The finite Wick tables give the whole axial forms on this basis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

private theorem pair_of_table (F : Two) (h : PairSpan (F 0 pole))
    (he : ∀ i j, (4 * Real.pi) ^ 2 * F 0 pole (basisTest i) (basisTest j) =
      (target2 i j : ℝ) / 4) : PairAxis F := by
  apply pair_axis_of_basis F h
  intro i j
  apply mul_left_cancel₀ (by positivity : (4 * Real.pi) ^ 2 ≠ 0)
  rw [he, target2_eq, project_basis, project_basis]
  have hp := Real.pi_pos
  field_simp
  ring

private theorem triple_of_table (F : Three) (h : TripleSpan (F (-pole) 0 pole)) (p q : ℤ)
    (hd : 9 ∣ 4 * p - 6 * q)
    (he : ∀ i j k, 8 * (4 * Real.pi) ^ 3 * F (-pole) 0 pole
      (basisTest i) (basisTest j) (basisTest k) = -(target3 p q i j k : ℝ) / 32) :
    TripleAxis F (-(p : ℝ) / 32) (-(q : ℝ) / 32) := by
  apply triple_axis_of_basis F _ _ h
  intro i j k
  rw [he, target3_eq p q hd]
  ring

theorem scalar_pair_axis : PairAxis scalarPair :=
  pair_of_table scalarPair (scalarPair_span 0 pole) scalarPair_basis

theorem scalar_triple_axis : TripleAxis scalarTriple (-675 / 32) (-126 / 32) := by
  simpa only [Int.cast_ofNat] using triple_of_table scalarTriple
    (scalarTriple_span (-pole) 0 pole) 675 126 (by decide) scalarTriple_basis

theorem majorana_pair_axis : PairAxis majoranaPair :=
  pair_of_table majoranaPair (majoranaPair_span 0 pole) majoranaPair_basis

theorem majorana_triple_axis : TripleAxis majoranaTriple (-540 / 32) (-144 / 32) := by
  simpa only [Int.cast_ofNat] using triple_of_table majoranaTriple
    (majoranaTriple_span (-pole) 0 pole) 540 144 (by decide) majoranaTriple_basis

end StressTensor.IsingIII.TTT.Wick
end
