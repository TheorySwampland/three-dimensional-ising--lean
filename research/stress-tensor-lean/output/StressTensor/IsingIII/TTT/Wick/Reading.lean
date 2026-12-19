module

public import StressTensor.IsingIII.TTT.Wick.Normalize
public import StressTensor.IsingIII.TTT.Wick.ScalarReading
public import StressTensor.IsingIII.TTT.Wick.FermionValue

/-! Physical axial readings of the two finite Wick expansions. The
distance product is two at the three chosen points, and contributes
the factor eight independently of the scalar pairing multiplicity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

theorem scalar_tt (a b : Diag) :
    (4 * Real.pi) ^ 2 * scalarTT 0 pole (test a) (test b) =
      2 * (scalar2 a b : ℝ) / (16 * 32) ^ 2 := by
  rw [scalarTT_eq, scalar_double]
  have hp := Real.pi_pos
  field_simp

theorem scalar_ttt (a b c : Diag) :
    8 * (4 * Real.pi) ^ 3 * scalarTTT (-pole) 0 pole (test a) (test b) (test c) =
      8 * 8 * (scalar3 a b c : ℝ) / (16 * 32) ^ 3 := by
  rw [scalarTTT_eq, scalar_triangle]
  have hp := Real.pi_pos
  field_simp

theorem majorana_tt (a b : Diag) :
    (4 * Real.pi) ^ 2 * majoranaTT 0 pole (test a) (test b) =
      -(1 / 2 : ℝ) * (fermion2 a b : ℝ) / (4 * 32) ^ 2 := by
  rw [majoranaTT_eq, dirac_double]
  have hp := Real.pi_pos
  field_simp

theorem majorana_ttt (a b c : Diag) :
    8 * (4 * Real.pi) ^ 3 * majoranaTTT (-pole) 0 pole (test a) (test b) (test c) =
      8 * (-(1 / 2 : ℝ)) * (fermion3 a b c : ℝ) / (4 * 32) ^ 3 := by
  rw [majoranaTTT_eq,
    dirac_triangle neg_one_step neg_one_step two_step left_edge short_edge long_edge,
    dirac_triangle neg_two_step one_step one_step long_back short_back left_back,
    fermion3, Int.cast_add, ← add_div]
  have hp := Real.pi_pos
  field_simp

/-- Two real scalar diagonal stresses, at distance one. -/
theorem scalar_two :
    (4 * Real.pi) ^ 2 * scalarTT 0 pole longitudinal longitudinal = 9 / 4 ∧
    (4 * Real.pi) ^ 2 * scalarTT 0 pole transverse transverse = 3 := by
  rw [← test_n, ← test_w, scalar_tt, scalar_tt]
  exact ⟨scalar2_nn_real, scalar2_ww_real⟩

/-- The two scalar three-stress readings in the NNN, WNW order. -/
theorem scalar_three :
    8 * (4 * Real.pi) ^ 3 * scalarTTT (-pole) 0 pole longitudinal longitudinal longitudinal =
      -675 / 32 ∧
    8 * (4 * Real.pi) ^ 3 * scalarTTT (-pole) 0 pole transverse longitudinal transverse =
      -126 / 32 := by
  rw [← test_n, ← test_w, scalar_ttt, scalar_ttt]
  exact ⟨scalar3_nnn_real, scalar3_wnw_real⟩

/-- Two Majorana diagonal stresses, with the same two-point normalization. -/
theorem majorana_two :
    (4 * Real.pi) ^ 2 * majoranaTT 0 pole longitudinal longitudinal = 9 / 4 ∧
    (4 * Real.pi) ^ 2 * majoranaTT 0 pole transverse transverse = 3 := by
  rw [← test_n, ← test_w, majorana_tt, majorana_tt]
  exact ⟨fermion2_nn_real, fermion2_ww_real⟩

/-- The two Majorana three-stress readings in the NNN, WNW order. -/
theorem majorana_three :
    8 * (4 * Real.pi) ^ 3 * majoranaTTT (-pole) 0 pole longitudinal longitudinal longitudinal =
      -540 / 32 ∧
    8 * (4 * Real.pi) ^ 3 * majoranaTTT (-pole) 0 pole transverse longitudinal transverse =
      -144 / 32 := by
  rw [← test_n, ← test_w, majorana_ttt, majorana_ttt]
  exact ⟨fermion3_nnn_real, fermion3_wnw_real⟩

end StressTensor.IsingIII.TTT.Wick
end
