module

public import StressTensor.IsingIII.TTT.Wick.Contraction
public import StressTensor.IsingIII.TTT.Wick.Majorana

/-! Signed axial displacements and normalization of the scalar and
spinor loop traces. Each differentiated edge removes the same scale,
independently of its endpoint modes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

theorem neg_one_step : IsStep (-1) := Or.inr (Or.inl rfl)

theorem one_step : IsStep 1 := Or.inr (Or.inr (Or.inl rfl))

theorem neg_two_step : IsStep (-2) := Or.inl rfl

theorem two_step : IsStep 2 := Or.inr (Or.inr (Or.inr rfl))

theorem short_edge : (0 : Point 2) - pole = ((-1 : ℤ) : ℝ) • pole := by simp

theorem short_back : pole - (0 : Point 2) = ((1 : ℤ) : ℝ) • pole := by simp

theorem left_edge : -pole - (0 : Point 2) = ((-1 : ℤ) : ℝ) • pole := by simp

theorem left_back : (0 : Point 2) - -pole = ((1 : ℤ) : ℝ) • pole := by simp

theorem long_edge : pole - -pole = ((2 : ℤ) : ℝ) • pole := by simp [two_smul]

theorem long_back : -pole - pole = ((-2 : ℤ) : ℝ) • pole := by
  rw [Int.cast_neg, Int.cast_ofNat, neg_smul, two_smul]
  abel

theorem axial_distance :
    radius (-pole - 0) = 1 ∧ radius ((0 : Point 2) - pole) = 1 ∧ radius (pole - -pole) = 2 := by
  norm_num [radius, pole, Pi.single_apply, Fin.sum_univ_succ]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

variable {s t u : ℤ} {x y z : Point 2}

theorem spin_edge (hs : IsStep s) (he : x - y = (s : ℝ) • pole)
    (i : Index) (m : Bool) (j : Index) (n : Bool) :
    gamma (spinVector x y i m j n) =
      (((32 * (4 * Real.pi))⁻¹ : ℝ) : ℂ) • gamma (asPoint (fermionEdge s i m j n)) := by
  rw [spinVector_eq hs he, gamma_smul]
  rfl

theorem spin_double (i : Index) (m : Bool) (j : Index) (n : Bool) :
    spinDouble 0 pole i m j n =
      (trace4 i (fermionEdge (-1) i m j n) j (fermionEdge 1 j n i m) : ℝ) /
        (32 * (4 * Real.pi)) ^ 2 := by
  rw [spinDouble, spin_edge neg_one_step short_edge, spin_edge one_step short_back]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, trace4_eq,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem spin_triangle (hs : IsStep s) (ht : IsStep t) (hu : IsStep u)
    (hxy : x - y = (s : ℝ) • pole) (hyz : y - z = (t : ℝ) • pole)
    (hzx : z - x = (u : ℝ) • pole)
    (i : Index) (m : Bool) (j : Index) (n : Bool) (k : Index) (l : Bool) :
    spinTriangle x y z i m j n k l =
      (trace6 i (fermionEdge s i m j n) j (fermionEdge t j n k l)
        k (fermionEdge u k l i m) : ℝ) / (32 * (4 * Real.pi)) ^ 3 := by
  rw [spinTriangle, spin_edge hs hxy, spin_edge ht hyz, spin_edge hu hzx]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, trace6_eq,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end StressTensor.IsingIII.TTT.Wick
end
