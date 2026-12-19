module

public import StressTensor.IsingIII.TTT.Linear

/-! Differentiating the axial form when both end polarizations move.
Entrywise derivatives suffice, by finite expansion in matrix units. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint

variable {K : Kernel}

private theorem axial_expansion (K : Kernel) (A B C : Tensor) :
    axial K A B C = ∑ i, ∑ j, A i j * axial K (single i j 1) B C := by
  conv => lhs; rw [← slot_apply, matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : single i j (A i j) = A i j • (single i j 1 : Tensor) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, slot_apply]

private theorem derivative_last (h : IsAdmissible K) {R : ℝ → Tensor} {R' : Tensor}
    (hR : ∀ i j, HasDerivAt (fun t => R t i j) (R' i j) 0) (A B : Tensor) :
    HasDerivAt (fun t => axial K A B (R t)) (axial K A B R') 0 := by
  have he (C : Tensor) : axial K A B C = ∑ i, ∑ j, C i j * axial K (single i j 1) B A :=
    (axial_swap₁₃ h C B A).trans (axial_expansion K C B A)
  simp only [he]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hR i j).mul_const _

/-- The product rule with the middle polarization held fixed. -/
theorem axial_derivative (h : IsAdmissible K) {P R : ℝ → Tensor} {P' R' : Tensor}
    (hP : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) 0)
    (hR : ∀ i j, HasDerivAt (fun t => R t i j) (R' i j) 0) (B : Tensor) :
    HasDerivAt (fun t => axial K (P t) B (R t))
      (axial K P' B (R 0) + axial K (P 0) B R') 0 := by
  have he : (fun t => axial K (P t) B (R t)) =
      fun t => ∑ i, ∑ j, P t i j * axial K (single i j 1) B (R t) :=
    funext fun t => axial_expansion K (P t) B (R t)
  rw [he, axial_expansion K P' B (R 0), axial_expansion K (P 0) B R',
    ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hP i j).fun_mul (derivative_last h hR _ B)

end StressTensor.IsingIII.TTT
end
