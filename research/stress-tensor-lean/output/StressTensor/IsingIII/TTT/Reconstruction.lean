module

public import StressTensor.IsingIII.TTT.Direction

/-! Linear reconstruction with one frame fixed before quantifying over
kernels. The inputs are the NNN and WNW readings, so the coefficient
of the transverse contraction is half the second input. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K L : Kernel} {x : Config 2 3} {Q : Tensor} {r : ℝ}

/-- Evaluate the conserved axial expression at the two supplied readings. -/
def evaluate (p q : ℝ) (A B C : Tensor) : ℝ :=
  form p (-4 * q) (q / 2) (4 * (p - 3 * (q / 2)) / 9) (polar A) (polar B) (polar C)

theorem axial_evaluate (h : IsAdmissible K) (A B C : Tensor) :
    axial K A B C = evaluate (axial K longitudinal longitudinal longitudinal)
      (axial K transverse longitudinal transverse) A B C := by
  rw [conserved_axial h, evaluate, gamma, alpha]
  congr 1
  ring

theorem evaluate_linear (p q : ℝ) (A B C : Tensor) :
    evaluate p q A B C = evaluate 1 0 A B C * p + evaluate 0 1 A B C * q := by
  unfold evaluate form
  ring

/-- Pull the two-reading expression back to finite separated points.
The only geometric choice is the orthogonal frame Q. -/
def reconstruct (Q : Tensor) (x : Config 2 3) (A : Fin 3 → Tensor) (p q : ℝ) : ℝ :=
  evaluate p q (carry Q (x 0) (x 2) (A 0)) (carry Q (x 1) (x 2) (A 1))
    (carryLast Q (A 2)) / weight (x 0) (x 1) (x 2)

theorem reconstruct_linear (Q : Tensor) (x : Config 2 3) (A : Fin 3 → Tensor) (p q : ℝ) :
    reconstruct Q x A p q = reconstruct Q x A 1 0 * p + reconstruct Q x A 0 1 * q := by
  unfold reconstruct
  rw [evaluate_linear p q, add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- For *every* compatible frame the result is the original separated
reading. Neither the frame nor its scale depends on the kernel. -/
theorem reconstruct_eq (hx : Function.Injective x) (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (hd : r • Q.mulVec pole = displacement (x 0) (x 1) (x 2))
    (A : Fin 3 → Tensor) (h : IsAdmissible K) :
    K x A = reconstruct Q x A (axial K longitudinal longitudinal longitudinal)
      (axial K transverse longitudinal transverse) := by
  have h₀₁ := hx.ne (by decide : (0 : Fin 3) ≠ 1)
  have h₀₂ := hx.ne (by decide : (0 : Fin 3) ≠ 2)
  have h₁₂ := hx.ne (by decide : (1 : Fin 3) ≠ 2)
  have he := reduced_frame h h₀₁ h₀₂ h₁₂ hQ hr hd (A 0) (A 1) (A 2)
  rw [reduced, triple_eta, triple_eta, axial_evaluate h] at he
  rw [reconstruct, eq_div_iff (weight_pos h₀₁ h₀₂ h₁₂).ne', mul_comm, he]

/-- The same pair of coefficients works for all admissible kernels. -/
theorem reconstruction (x : Config 2 3) (hx : Function.Injective x) (A : Fin 3 → Tensor) :
    ∃ a b : ℝ, ∀ K : Kernel, IsAdmissible K →
      K x A = a * axial K longitudinal longitudinal longitudinal +
        b * axial K transverse longitudinal transverse := by
  obtain ⟨Q, r, hQ, hr, hd⟩ := frame_exists (hx.ne (by decide : (0 : Fin 3) ≠ 1)) (x 2)
  refine ⟨reconstruct Q x A 1 0, reconstruct Q x A 0 1, fun K h => ?_⟩
  rw [reconstruct_eq hx hQ hr hd A h, reconstruct_linear]

/-- Equality on just the two axial readings implies equality at every
separated configuration, with no restriction on the tests. -/
theorem determined (hK : IsAdmissible K) (hL : IsAdmissible L)
    (hn : axial K longitudinal longitudinal longitudinal = axial L longitudinal longitudinal longitudinal)
    (hw : axial K transverse longitudinal transverse = axial L transverse longitudinal transverse)
    (x : Config 2 3) (hx : Function.Injective x) (A : Fin 3 → Tensor) : K x A = L x A := by
  obtain ⟨a, b, he⟩ := reconstruction x hx A
  rw [he K hK, he L hL, hn, hw]

end StressTensor.IsingIII.TTT
end
