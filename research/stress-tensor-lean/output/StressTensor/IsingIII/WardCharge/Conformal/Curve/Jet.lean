module

public import StressTensor.IsingIII.WardCharge.Conformal.Curve.Pole
public import StressTensor.IsingIII.WardCharge.Conformal.Similarity
public import UniqueCFT.Conformal.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! Apply the special conformal motion first and a similarity second.
The two velocity, dilation and rotation derivatives then add at zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal.Curve

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open UniqueCFT (specialDenom specialMap sqLength radius_sq sqLength_pos)
open UniqueCFT.Observation (localFrame localFrame_mulVec)
open UniqueCFT.Kelvin (inv)
open scoped Topology

theorem denom_zero (u : Point 2) : specialDenom 0 u = 1 := by
  simp [specialDenom, sqLength]

theorem special_zero (u : Point 2) : specialMap 0 u = u := by
  simp [specialMap, denom_zero]

theorem frame_zero (u : Point 2) : localFrame 0 u = 1 := by
  simp [localFrame, sqLength]

theorem denom_pos (c u : Point 2) : 0 < specialDenom ((0 : ℝ) • c) u := by
  rw [zero_smul, denom_zero]
  exact one_pos

theorem special_deriv (c u : Point 2) :
    HasDerivAt (fun t : ℝ => specialMap (t • c) u) (UniqueCFT.wardVector c u) 0 := by
  simpa only [zero_smul, special_zero] using UniqueCFT.hasDerivAt_specialMap (denom_pos c u)

theorem scale_deriv (c u : Point 2) :
    HasDerivAt (fun t : ℝ => (specialDenom (t • c) u)⁻¹) (2 * (c ⬝ᵥ u)) 0 := by
  apply ((UniqueCFT.hasDerivAt_specialDenom (denom_pos c u)).inv (denom_pos c u).ne').congr_deriv
  simp [special_zero, denom_zero]

/-- The moving frame has infinitesimal rotation with the component
index preceding the coordinate of differentiation. -/
theorem frame_deriv (c u : Point 2) :
    HasDerivAt (fun t : ℝ => localFrame (t • c) u)
      ((2 : ℝ) • (Matrix.vecMulVec u c - Matrix.vecMulVec c u) : Tensor) 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  simp only [localFrame, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, UniqueCFT.sqLength_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have ht := hasDerivAt_id' (0 : ℝ)
  have ha := (hasDerivAt_const (0 : ℝ) ((1 : Tensor) i j)).sub
    (((ht.mul_const (c i)).mul_const (u j)).const_mul 2)
  have hb := (ht.mul_const (c j)).sub
    (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (sqLength c)).mul_const (u j))
  have hc := hasDerivAt_pi.mp (special_deriv c u) i
  apply (ha.add ((hc.mul hb).const_mul 2)).congr_deriv
  simp only [zero_smul, special_zero, Pi.sub_apply]
  ring

/-- The scalar factor of the final similarity. It is positive on some
neighborhood of zero without a sign restriction on the dilation rate. -/
def ratio (g : Generator) (t : ℝ) : ℝ := 1 + t * g.rate

theorem ratio_zero (g : Generator) : ratio g 0 = 1 := by simp [ratio]

theorem ratio_deriv (g : Generator) : HasDerivAt (ratio g) g.rate 0 := by
  exact (((hasDerivAt_id' (0 : ℝ)).mul_const g.rate).const_add 1).congr_deriv (one_mul _)

def motion (g : Generator) : Motion where
  point t u := ratio g t • (spin g.R t).mulVec (specialMap (t • g.c) u) + t • g.b
  scale t u := ratio g t * (specialDenom (t • g.c) u)⁻¹
  frame t u := spin g.R t * localFrame (t • g.c) u

theorem motion_at (g : Generator) (u : Point 2) : (motion g).At g u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [motion, ratio_zero, special_zero, spin_zero]
  · simp [motion, ratio_zero, denom_zero]
  · simp [motion, spin_zero, frame_zero]
  · have h := (ratio_deriv g).fun_smul (mulVec_deriv (spin_deriv g.R) (special_deriv g.c u))
    refine (h.add ((hasDerivAt_id' (0 : ℝ)).smul_const g.b)).congr_deriv ?_
    rw [zero_smul, special_zero, ratio_zero, spin_zero, Matrix.one_mulVec, Matrix.one_mulVec,
      one_smul, one_smul, UniqueCFT.wardVector, ConformalCharge.velocity, radius_sq]
    abel
  · exact ((ratio_deriv g).mul (scale_deriv g.c u)).congr_deriv (by
      simp only [zero_smul, denom_zero, inv_one, mul_one, ratio_zero, one_mul, dilation])
  · have h := matrix_deriv (spin_deriv g.R) (frame_deriv g.c u)
    rw [zero_smul, frame_zero, spin_zero, mul_one, one_mul] at h
    exact h

end StressTensor.IsingIII.WardCharge.Conformal.Curve
end
