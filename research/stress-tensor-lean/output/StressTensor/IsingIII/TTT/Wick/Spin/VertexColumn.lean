module

public import StressTensor.IsingIII.TTT.Wick.Spin.Frame
import StressTensor.IsingIII.TTT.BasisKernel.Algebra

/-! The two Clifford contractions of a projected column vanish.
The derivative index and the generator index rotate back by the
same orthogonal frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint StressTensor.IsingIII.TTT.BasisKernel

variable {D : Frame} {a : ℝ}

private theorem gamma_sum (f : Index → Point 2) :
    gamma (∑ i, f i) = ∑ i, gamma (f i) := by
  simp only [Fin.sum_univ_three, gamma_add]

private theorem expand (v : Point 2) :
    (∑ i : Index, v i • (Pi.single i 1 : Point 2)) = v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem column_eq (A : Tensor) (j : Index) :
    column A j = gamma (fun i => project A i j / 2) := by
  conv => rhs; rw [← expand (fun i => project A i j / 2)]
  rw [gamma_sum]
  simp only [gamma_smul, column, pauli]

private theorem column_comm (A : Tensor) :
    (∑ j, column A j * pauli j) = ∑ j, pauli j * column A j := by
  have hs : (project A).transpose = project A := by
    rw [project_eq_st]
    exact (Polar.symmetric _).eq
  simp only [column, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show project A i j = project A j i from congrFun (congrFun hs j) i]

private theorem column_anticommute (A : Tensor) (j : Index) :
    column A j * pauli j + pauli j * column A j = (project A j j : ℂ) • (1 : SpinMatrix) := by
  rw [column_eq, pauli, gamma_anticommute]
  congr 1
  simp only [pairing, dotProduct_single, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Each Clifford contraction is zero. Symmetry identifies the two
orders and the trace-free condition kills their sum. -/
theorem column_cancel (A : Tensor) :
    (∑ j, column A j * pauli j) = 0 ∧ (∑ j, pauli j * column A j) = 0 := by
  have ht : (project A).trace = 0 := by
    rw [project_eq_st]
    exact Polar.traceless _
  have he : (∑ j, column A j * pauli j) + (∑ j, pauli j * column A j) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [column_anticommute, ← Finset.sum_smul, ← Complex.ofReal_sum]
    change ((project A).trace : ℂ) • (1 : SpinMatrix) = 0
    rw [ht, Complex.ofReal_zero, zero_smul]
  rw [column_comm, ← two_smul ℂ] at he
  have hz := (smul_eq_zero.mp he).resolve_left two_ne_zero
  exact ⟨(column_comm A).trans hz, hz⟩

private theorem regular_gamma (h : Regular D a) (v : Point 2) :
    D.U * gamma v * D.U = (a : ℂ) • gamma (D.Q.transpose.mulVec v) := by
  rw [← expand v, Matrix.mulVec_sum, gamma_sum, gamma_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gamma_smul, Matrix.mul_smul, Matrix.smul_mul, ← pauli, h.2.1,
    Matrix.mulVec_smul, gamma_smul, smul_comm]

private theorem projected_rotation (hQ : D.Q.transpose * D.Q = 1) (A : Tensor) :
    D.Q.transpose * project (transform D.Q A) * D.Q = project A := by
  rw [project_eq_st, st_transform hQ, project_eq_st, transform, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hQ, Matrix.mul_one]

private theorem vector_sum (hQ : D.Q.transpose * D.Q = 1) (A : Tensor) (k : Index) :
    (∑ j : Index, D.Q j k • D.Q.transpose.mulVec
      (fun i => project (transform D.Q A) i j / 2)) = (fun i => project A i k / 2) := by
  funext i
  have he := congrFun (congrFun (projected_rotation hQ A) i) k
  simp only [Matrix.mul_apply] at he
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [← he, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Rotation of the derivative column and the spinor sandwich leave
the common scalar factor a times the differential scale. -/
theorem column_act (h : Regular D a) (A : Tensor) (k : Index) :
    (∑ j : Index, ((D.scale * D.Q j k : ℝ) : ℂ) •
      (D.U * column (transform D.Q A) j * D.U)) =
      ((a * D.scale : ℝ) : ℂ) • column A k := by
  rw [column_eq A, ← vector_sum h.1 A k, gamma_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [column_eq, regular_gamma h, gamma_smul, smul_smul, smul_smul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1
  ring

end StressTensor.IsingIII.TTT.Wick.Spin
end
