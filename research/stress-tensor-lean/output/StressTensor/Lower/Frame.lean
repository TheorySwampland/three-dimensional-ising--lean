module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated

/-! Five explicit orthogonal images of a single shear span all
symmetric traceless matrices. The coefficients are linear in the test. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- Frobenius pairing with a symmetric tensor reads its (0,1) entry. -/
def cross : Tensor :=
  (1 / 2 : ℝ) • (Matrix.single 0 1 1 + Matrix.single 1 0 1)

def halfRoot : ℝ := Real.sqrt (1 / 2)

private theorem t_sq : halfRoot * halfRoot = 1 / 2 := by
  rw [← sq, halfRoot, Real.sq_sqrt (by norm_num)]

/-- Three coordinate swaps and two 45-degree changes of axes. -/
def frame : Fin 5 → Tensor :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 0, 1; 0, 1, 0],
    !![0, 0, 1; 1, 0, 0; 0, 1, 0],
    !![halfRoot, halfRoot, 0; 0, 0, 1; halfRoot, -halfRoot, 0],
    !![0, 0, 1; halfRoot, halfRoot, 0; halfRoot, -halfRoot, 0]]

def basis : Fin 5 → Tensor :=
  ![!![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 1, 0],
    !![1, 0, 0; 0, 0, 0; 0, 0, -1],
    !![0, 0, 0; 0, 1, 0; 0, 0, -1]]

def component (A : Tensor) : Fin 5 → ℝ := ![A 0 1, A 0 2, A 1 2, A 0 0, A 1 1]

set_option maxHeartbeats 800000 in
theorem frame_orthogonal (i : Fin 5) : (frame i).transpose * frame i = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [frame, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, t_sq]

private theorem cross_twice :
    (2 : ℝ) • cross = !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cross, Matrix.single_apply]

set_option maxHeartbeats 1200000 in
theorem basis_eq (i : Fin 5) : basis i = (2 : ℝ) • transform (frame i) cross := by
  rw [transform, ← Matrix.smul_mul, ← Matrix.mul_smul, cross_twice]
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [frame, basis, Matrix.mul_apply, Fin.sum_univ_succ, t_sq]

private theorem basis_expansion (A : Tensor) (hA : A.IsSymm) (ht : A.trace = 0) :
    A = ∑ i, component A i • basis i := by
  have he (i j : Fin 3) : A j i = A i j := congrArg (fun M : Tensor => M i j) hA.eq
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [component, basis, Fin.sum_univ_succ, Matrix.smul_apply] <;>
    linarith only [ht, he 0 1, he 0 2, he 1 2]

theorem expansion (A : Tensor) (hA : A.IsSymm) (ht : A.trace = 0) :
    A = ∑ i, (component A i * 2) • transform (frame i) cross := by
  simpa only [basis_eq, smul_smul] using basis_expansion A hA ht

def cost (A : Tensor) : ℝ := ∑ i, |component A i * 2|

theorem cost_nonneg (A : Tensor) : 0 ≤ cost A := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cost_smul (a : ℝ) (A : Tensor) : cost (a • A) = |a| * cost A := by
  have he (i : Fin 5) : component (a • A) i = a * component A i := by
    fin_cases i <;> simp [component]
  simp only [cost, he, mul_assoc, abs_mul, Finset.mul_sum]

@[simp] theorem cost_zero : cost 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using cost_smul 0 (0 : Tensor)

end StressTensor.Lower
end
