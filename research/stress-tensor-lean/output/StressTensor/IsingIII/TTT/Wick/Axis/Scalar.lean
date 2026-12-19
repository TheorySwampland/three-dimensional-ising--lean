module

public import StressTensor.IsingIII.TTT.Wick.Axis.ScalarVertex

/-! The physical scalar pair and triangle on every ordered combination
of the five basis tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

/-- Normalized scalar pair on any two axial basis tests. -/
theorem scalarPair_basis (i j : Fin 5) :
    (4 * Real.pi) ^ 2 * scalarPair 0 pole (basisTest i) (basisTest j) =
      (target2 i j : ℝ) / 4 := by
  have hp : scalarPair 0 pole (basisTest i) (basisTest j) =
      2 * ((scalarPairSum i j : ℝ) / (16 * (16 * (32 * (4 * Real.pi)) ^ 2))) := by
    rw [scalarPair, scalarPairSum]
    apply congrArg ((2 : ℝ) * ·)
    apply scalarVertex_sparse i
    intro a a' ha ha'
    apply scalarVertex_sparse j
    intro b b' hb hb'
    rw [scalarLink_eq neg_one_step short_edge a b' ha hb',
      scalarLink_eq one_step short_back b a' hb ha', Int.cast_mul]
    ring
  rw [hp, scalarPairSum_eq, Int.cast_mul, Int.cast_ofNat]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- Both the multiplicity of the connected scalar cycle and the
geometric axial weight contribute a factor of eight. -/
theorem scalarTriple_basis (i j k : Fin 5) :
    8 * (4 * Real.pi) ^ 3 * scalarTriple (-pole) 0 pole (basisTest i) (basisTest j) (basisTest k) =
      -(target3 675 126 i j k : ℝ) / 32 := by
  have ht : scalarTriple (-pole) 0 pole (basisTest i) (basisTest j) (basisTest k) =
      8 * ((scalarTripleSum i j k : ℝ) / (16 * (16 * (16 * (32 * (4 * Real.pi)) ^ 3)))) := by
    rw [scalarTriple, scalarTripleSum]
    apply congrArg ((8 : ℝ) * ·)
    apply scalarVertex_sparse i
    intro a a' ha ha'
    apply scalarVertex_sparse j
    intro b b' hb hb'
    apply scalarVertex_sparse k
    intro c c' hc hc'
    rw [scalarLink_eq neg_one_step left_edge a b' ha hb',
      scalarLink_eq neg_one_step short_edge b c' hb hc',
      scalarLink_eq two_step long_edge c a' hc ha', Int.cast_mul, Int.cast_mul]
    ring
  rw [ht, scalarTripleSum_eq, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  have hπ := Real.pi_pos
  field_simp
  ring

end StressTensor.IsingIII.TTT.Wick
end
