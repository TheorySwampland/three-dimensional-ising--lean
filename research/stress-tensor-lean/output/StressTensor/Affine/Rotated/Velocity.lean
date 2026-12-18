module

public import StressTensor.Affine.Rotated.Size

/-! Physical affine velocity and its exact lattice realization in the
original coordinate frame. Rotation acts on the point and the velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Local
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Matrix

variable {U : Tensor} {s : ℕ}

theorem transform_mulVec (hU : U.transpose * U = 1) (A : Tensor) (x : Point 2) :
    transform U A *ᵥ (U *ᵥ x) = U *ᵥ (A *ᵥ x) := by
  rw [transform, mulVec_mulVec, Matrix.mul_assoc, hU, mul_one, mulVec_mulVec]

theorem transform_coord (hU : U.transpose * U = 1) (A : Tensor) (o x : Point 2) :
    transform U A *ᵥ (x-o) = U *ᵥ (A *ᵥ coord U o x) :=
  (congrArg ((transform U A).mulVec) (coord_inverse hU o x).symm).trans
    (transform_mulVec hU A (coord U o x))

def speed (A : Tensor) (o : Point 2) (s : ℕ) (i : Site) : Point 2 :=
  (s:ℝ) • A.mulVec (latticePoint (Grid.mesh s) i - o)

theorem speed_transform (hU : U.transpose * U = 1) (A : Tensor) (o : Point 2)
    (s : ℕ) (i : Site) :
    speed (transform U A) o s i =
      U *ᵥ ((s:ℝ) • (A *ᵥ coord U o (latticePoint (Grid.mesh s) i))) := by
  rw [speed, transform_coord hU, mulVec_smul]

theorem speed_at_site (hs : 0 < s) (A : Tensor) (z : Site) :
    speed A (latticePoint (Grid.mesh s) z) s = velocity A z := by
  have hs' : (s:ℝ) ≠ 0 := by positivity
  funext i
  rw [speed, velocity, ← mulVec_smul]
  congr 1
  funext d
  rw [Grid.mesh_eq s hs, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, latticePoint,
    latticePoint, latticePoint, Pi.sub_apply, Int.cast_sub, one_mul, mul_sub]
  rw [mul_inv_cancel_left₀ hs', mul_inv_cancel_left₀ hs']

theorem speed_zero (hs : 0 < s) (A : Tensor) : speed A 0 s = velocity A 0 := by
  have hz : latticePoint (Grid.mesh s) 0 = 0 := by funext i; simp [latticePoint]
  exact hz ▸ speed_at_site hs A 0

end StressTensor.Affine.Rotated
end
