module

public import QFTModel.Ising3D.Definition
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! The image of an integral scaled orthogonal matrix in dimension
three has index equal to the cube of the scale. The determinant may
have either sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTModel.Ising3D

variable (s : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : A.transpose * A = (s:ℤ)^2 • (1 : Matrix (Fin 3) (Fin 3) ℤ))

include h

theorem det_natAbs : A.det.natAbs = s^3 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one] at hd
  have hn := congrArg Int.natAbs hd
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at hn
  apply (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  rw [sq, hn, ← pow_mul, ← pow_mul, mul_comm 2]

theorem injective_mulVec (hs : 0 < s) : Function.Injective A.mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  intro he
  have hn := det_natAbs s A h
  rw [he, Int.natAbs_zero] at hn
  exact (pow_pos hs 3).ne hn

/-- Exact cardinal of the lattice of offset classes. -/
theorem card_quotient (hs : 0 < s) :
    Nat.card (Site ⧸ LinearMap.range A.mulVecLin) = s^3 := by
  let e := LinearEquiv.ofInjective A.mulVecLin (injective_mulVec s A h hs)
  calc
    _ = (LinearMap.det (Matrix.toLin' A)).natAbs :=
      (Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e).symm
    _ = _ := by rw [LinearMap.det_toLin', det_natAbs s A h]

end StressTensor.Affine.Rotated
end
