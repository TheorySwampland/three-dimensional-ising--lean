module

public import StressTensor.IsingIII.TTT.BasisKernel.Derivative
public import StressTensor.IsingIII.TTT.BasisKernel.Linear
public import StressTensor.IsingIII.TTT.BasisKernel.Algebra
public import StressTensor.IsingIII.TTT.BasisKernel.Smooth

/-! The homogeneous tensor in inverted coordinates has degree minus
three. Its divergence can be checked on the reference axis alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open UniqueCFT
open StressTensor.ThreePoint (scaled_radius)

variable {p q : ℝ} {Q : Tensor} {r : ℝ} {z : Point 2}

def profileSlot (p q : ℝ) (A C : Tensor) (z : Point 2) : Tensor →ₗ[ℝ] ℝ :=
  (radius z ^ 3)⁻¹ • shapeSlot p q (inversionMatrix z) A (transform (inversionMatrix z) C)

theorem profileSlot_apply (p q : ℝ) (A C : Tensor) (z : Point 2) (B : Tensor) :
    profileSlot p q A C z B = profile p q A C z B := by
  rw [profileSlot, LinearMap.smul_apply, shapeSlot_apply, smul_eq_mul, profile,
    div_eq_mul_inv, mul_comm]

theorem reflection_conjugate (hQ : Q.transpose * Q = 1) (z : Point 2) :
    inversionMatrix (Q.mulVec z) = transform Q (inversionMatrix z) := by
  rw [transform, ← reflection_rotate hQ, Matrix.mul_assoc, mul_eq_one_symm hQ, Matrix.mul_one]

theorem profile_similarity (p q : ℝ) (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (A C : Tensor) (z : Point 2) (B : Tensor) :
    profile p q A C (r • Q.mulVec z) B = (r ^ 3)⁻¹ *
      profile p q (transform Q.transpose A) (transform Q.transpose C) z (transform Q.transpose B) := by
  have ht (D : Tensor) : transform Q (transform Q.transpose D) = D := by
    rw [transform_comp, mul_eq_one_symm hQ, transform_id]
  have he := shape_equiv p q hQ (inversionMatrix z) (transform Q.transpose A)
    (transform Q.transpose B) (transform (inversionMatrix z) (transform Q.transpose C))
  rw [← reflection_conjugate hQ, ht, ht, ← reflection_transport hQ, ht] at he
  rw [profile, reflection_scale hr.ne', scaled_radius hr, radius_mulVec hQ, he, profile,
    mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Vanishing of the homogeneous divergence at a fixed argument for
every choice of the two other tests. -/
def TransverseAt (p q : ℝ) (z : Point 2) : Prop :=
  ∀ (A C : Tensor) (b : Fin 3),
    (∑ d : Fin 3, fderiv ℝ (fun u => profile p q A C u (single d b 1)) z (Pi.single d 1)) = 0

theorem profile_transfer (h : TransverseAt p q pole) (hz : z ≠ 0) : TransverseAt p q z := by
  obtain ⟨Q, hQ, hd⟩ := exists_orthogonal_direction pole_radius hz
  have hr := radius_pos_of_ne _ hz
  intro A C b
  let G := profileSlot p q (transform Q.transpose A) (transform Q.transpose C)
  rw [← hd]
  apply similarity_div (x := pole) (F := profile p q A C) (G := G)
    (c := (radius z ^ 3)⁻¹) hQ hr
  · intro B
    rw [hd]
    exact (profile_smooth p q A C B hz).differentiableAt (by simp)
  · intro B
    simp only [G, profileSlot_apply]
    exact (profile_smooth _ _ _ _ _ pole_ne).differentiableAt (by simp)
  · intro u B
    simp only [G, profileSlot_apply, profile_similarity p q hQ hr]
  · intro j
    simp only [G, profileSlot_apply]
    exact h _ _ j

end StressTensor.IsingIII.TTT.BasisKernel
end
