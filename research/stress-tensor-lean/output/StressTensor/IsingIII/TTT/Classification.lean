module

public import StressTensor.IsingIII.TTT.Parity

/-! Derivation of the four-term collinear decomposition for a general
admissible kernel. No condition on the matrix tests is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

theorem vector_pair (h : IsAdmissible K) (B C : Polar) :
    axial K longitudinal B.vector C.vector = beta K * B.dot C := by
  have hx : axial K longitudinal tiltX tiltX = beta K := rfl
  simp only [Polar.vector, Polar.dot, axial_add₂ h, axial_add₃ h, axial_smul₂ h, axial_smul₃ h,
    axial_swap₂₃ h longitudinal tiltX tiltY, (odd_zero h).1, (quarter_turn h).1, hx]
  ring

theorem quad_pair (h : IsAdmissible K) (B C : Polar) :
    axial K longitudinal B.quad C.quad = gamma K * B.pair C := by
  simp only [Polar.quad, Polar.pair, axial_add₂ h, axial_add₃ h, axial_smul₂ h, axial_smul₃ h,
    axial_swap₂₃ h longitudinal transverse shear, (odd_zero h).2.1,
    (transverse_norm h).1, (transverse_norm h).2]
  ring

theorem quad_vector (h : IsAdmissible K) (A B C : Polar) :
    axial K A.quad B.vector C.vector = delta K * A.sandwich B C := by
  obtain ⟨_, _, hxy, hxx, hyy⟩ := odd_zero h
  have hd : axial K transverse tiltX tiltX = delta K := rfl
  simp only [Polar.quad, Polar.vector, Polar.sandwich, axial_add₁, axial_add₂ h, axial_add₃ h,
    axial_smul₁, axial_smul₂ h, axial_smul₃ h, axial_swap₂₃ h transverse tiltX tiltY,
    axial_swap₂₃ h shear tiltX tiltY, hxy, hxx, hyy, hd, (quarter_turn h).2, shear_mixed h]
  ring

theorem axial_tensor (h : IsAdmissible K) (A B C : Polar) :
    axial K A.tensor B.tensor C.tensor = form (alpha K) (beta K) (gamma K) (delta K) A B C := by
  rw [vector_parity h, quad_parity h]
  simp only [Polar.even, Polar.scalar, axial_add₁, axial_smul₁, axial_smul₂ h, axial_smul₃ h,
    vector_pair h, quad_pair h, quad_vector h, form, alpha]
  ring

/-- The full symmetric axial reading on three arbitrary tests. -/
theorem axial_formula (h : IsAdmissible K) (A B C : Tensor) :
    axial K A B C =
      form (alpha K) (beta K) (gamma K) (delta K) (polar A) (polar B) (polar C) := by
  rw [← axial_project h, axial_tensor h]

/-- The inverted-frame reading has just one vector sign reversal. -/
theorem chart_formula (h : IsAdmissible K) (A B C : Tensor) :
    pair K pole ((2 : ℝ) • pole) A B C =
      form (alpha K) (beta K) (gamma K) (delta K) (polar A) (polar B) (polar C).flip := by
  rw [axis_pair h, axial_formula h, polar_flip]

/-- The four contractions work at any separated triple, in any of its
adapted frames. -/
theorem frame_formula (h : IsAdmissible K) {u x y : Point 2} (hux : u ≠ x)
    (huy : u ≠ y) (hxy : x ≠ y) {Q : Tensor} {r : ℝ} (hQ : Q.transpose * Q = 1)
    (hr : 0 < r) (hd : r • Q.mulVec pole = displacement u x y) (A B C : Tensor) :
    reduced K u x y A B C = form (alpha K) (beta K) (gamma K) (delta K)
      (polar (carry Q u y A)) (polar (carry Q x y B)) (polar (transform Q.transpose C)).flip := by
  rw [reduced_frame h hux huy hxy hQ hr hd, axial_formula h, carryLast, polar_flip]

end StressTensor.IsingIII.TTT
end
