module

public import StressTensor.IsingIII.TTT.BasisKernel.Admissible
public import StressTensor.IsingIII.TTT.BasisKernel.Axis

/-! All pairs of readings are realized, and determine exactly one
restriction to separated configurations. No value on a collision
diagonal is compared. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {x : Config 2 3} {Q R : Tensor} {r s : ℝ}

theorem axial_kernel (p q : ℝ) (A B C : Tensor) :
    axial (kernel p q) A B C = evaluate p q A B C :=
  value_axis p q A B C

theorem readings (p q : ℝ) :
    axial (kernel p q) longitudinal longitudinal longitudinal = p ∧
    axial (kernel p q) transverse longitudinal transverse = q := by
  rw [axial_kernel, axial_kernel, evaluate, evaluate]
  obtain ⟨ha, hb⟩ := form_reading p (-4 * q) (q / 2) (4 * (p - 3 * (q / 2)) / 9)
  exact ⟨ha, hb.trans (mul_div_cancel₀ _ two_ne_zero)⟩

/-- The intrinsic expression agrees with the formula in every allowed
frame, without requiring a choice of frame in the definition. -/
theorem kernel_frame (p q : ℝ) (hx : Function.Injective x)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (hd : r • Q.mulVec pole = displacement (x 0) (x 1) (x 2)) (A : Fin 3 → Tensor) :
    kernel p q x A = reconstruct Q x A p q := by
  rw [reconstruct_eq hx hQ hr hd A (admissible p q), (readings p q).1, (readings p q).2]

theorem frame_independent (p q : ℝ) (hx : Function.Injective x)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (hd : r • Q.mulVec pole = displacement (x 0) (x 1) (x 2))
    (hR : R.transpose * R = 1) (hs : 0 < s)
    (he : s • R.mulVec pole = displacement (x 0) (x 1) (x 2)) (A : Fin 3 → Tensor) :
    reconstruct Q x A p q = reconstruct R x A p q :=
  (kernel_frame p q hx hQ hr hd A).symm.trans (kernel_frame p q hx hR hs he A)

/-- Exactly two real amplitudes parameterize the separated values.
The uniqueness conclusion deliberately ranges only over injective x. -/
theorem realization (p q : ℝ) :
    ∃ K : Kernel, IsAdmissible K ∧
      axial K longitudinal longitudinal longitudinal = p ∧
      axial K transverse longitudinal transverse = q ∧
      ∀ L : Kernel, IsAdmissible L →
        axial L longitudinal longitudinal longitudinal = p →
        axial L transverse longitudinal transverse = q →
        ∀ x : Config 2 3, Function.Injective x → ∀ A : Fin 3 → Tensor, L x A = K x A := by
  obtain ⟨hn, hw⟩ := readings p q
  exact ⟨kernel p q, admissible p q, hn, hw, fun _ hL hn' hw' =>
    determined hL (admissible p q) (hn'.trans hn.symm) (hw'.trans hw.symm)⟩

end StressTensor.IsingIII.TTT.BasisKernel
end
