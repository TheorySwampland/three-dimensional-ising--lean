module

public import StressTensor.IsingIII.TTT.Wick.Radial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Third and fourth coordinate derivatives of the scalar propagator.
The angular polynomials are divided by the corresponding radial powers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open scoped Topology ContDiff

variable {x : Point 2}

theorem jet_three (hx : x ≠ 0) (i j k : Index) :
    jet [i, j, k] x =
      (-15 * (x i / radius x) * (x j / radius x) * (x k / radius x) +
       3 * ((kr i j : ℝ) * (x k / radius x) + (kr i k : ℝ) * (x j / radius x) +
         (kr j k : ℝ) * (x i / radius x))) / radius x ^ 4 := by
  have he := next_jet hx i [j, k] (fun _ hy => jet_two hy j k)
  have hp := (radius_pos_of_ne _ hx).ne'
  have hd := ((((direction_deriv hx i j).const_mul 3).fun_mul
    (direction_deriv hx i k)).sub_const (kr j k : ℝ)).fun_div
    ((radius_deriv hx i).fun_pow 3) (by rw [shift_zero]; exact pow_ne_zero _ hp)
  rw [he.unique hd, shift_zero]
  norm_num
  field_simp
  ring

theorem jet_four (hx : x ≠ 0) (i j k l : Index) :
    jet [i, j, k, l] x =
      (105 * (x i / radius x) * (x j / radius x) * (x k / radius x) * (x l / radius x) -
       15 * ((kr i j : ℝ) * (x k / radius x) * (x l / radius x) +
         (kr i k : ℝ) * (x j / radius x) * (x l / radius x) +
         (kr i l : ℝ) * (x j / radius x) * (x k / radius x) +
         (kr j k : ℝ) * (x i / radius x) * (x l / radius x) +
         (kr j l : ℝ) * (x i / radius x) * (x k / radius x) +
         (kr k l : ℝ) * (x i / radius x) * (x j / radius x)) +
       3 * ((kr i j : ℝ) * (kr k l : ℝ) + (kr i k : ℝ) * (kr j l : ℝ) +
         (kr i l : ℝ) * (kr j k : ℝ))) / radius x ^ 5 := by
  have he := next_jet hx i [j, k, l] (fun _ hy => jet_three hy j k l)
  have hp := (radius_pos_of_ne _ hx).ne'
  have hj := direction_deriv hx i j
  have hk := direction_deriv hx i k
  have hl := direction_deriv hx i l
  have hm := ((hj.const_mul (-15)).fun_mul hk).fun_mul hl
  have hn := (((hl.const_mul (kr j k : ℝ)).fun_add (hk.const_mul (kr j l : ℝ))).fun_add
    (hj.const_mul (kr k l : ℝ))).const_mul 3
  have hd := (hm.fun_add hn).fun_div ((radius_deriv hx i).fun_pow 4)
    (by rw [shift_zero]; exact pow_ne_zero _ hp)
  rw [he.unique hd, shift_zero]
  norm_num
  field_simp
  ring

end StressTensor.IsingIII.TTT.Wick
end
