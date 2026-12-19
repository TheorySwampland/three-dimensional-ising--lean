module

public import StressTensor.IsingIII.TTT.Wick.Axial

/-! Specialize the physical Wick cycles to the signed edges. The factors
16 and 4 undo the scalar and fermion vertex scales. Each of the two or
three propagators restores an inverse sphere area and a factor of 1/32. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

theorem scalar_double (a b : Diag) :
    scalarDouble 0 pole (test a) (test b) =
      (scalar2 a b : ℝ) / (16 * 32 * (4 * Real.pi)) ^ 2 := by
  simp only [scalarDouble, scalarFold, scalarWeight_test, scalarLine_eq neg_one_step short_edge,
    scalarLine_eq one_step short_back, scalar2, scalarSum_eq, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
  ring

theorem scalar_triangle (a b c : Diag) :
    scalarTriangle (-pole) 0 pole (test a) (test b) (test c) =
      (scalar3 a b c : ℝ) / (16 * 32 * (4 * Real.pi)) ^ 3 := by
  simp only [scalarTriangle, scalarFold, scalarWeight_test,
    scalarLine_eq neg_one_step left_edge, scalarLine_eq neg_one_step short_edge,
    scalarLine_eq two_step long_edge, scalar3, scalarSum_eq, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem dirac_double (a b : Diag) :
    diracDouble 0 pole (test a) (test b) =
      (fermion2 a b : ℝ) / (4 * 32 * (4 * Real.pi)) ^ 2 := by
  simp only [diracDouble, spinWeight_test, spin_double, fermion2, Int.cast_sum, Int.cast_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
  ring

theorem dirac_triangle {s t u : ℤ} {x y z : Point 2}
    (hs : IsStep s) (ht : IsStep t) (hu : IsStep u) (hxy : x - y = (s : ℝ) • pole)
    (hyz : y - z = (t : ℝ) • pole) (hzx : z - x = (u : ℝ) • pole) (a b c : Diag) :
    diracTriangle x y z (test a) (test b) (test c) =
      (fermionLoop a b c s t u : ℝ) / (4 * 32 * (4 * Real.pi)) ^ 3 := by
  simp only [diracTriangle, spinWeight_test, spin_triangle hs ht hu hxy hyz hzx,
    fermionLoop, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end StressTensor.IsingIII.TTT.Wick
end
