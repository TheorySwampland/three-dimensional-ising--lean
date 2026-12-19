module

public import StressTensor.IsingIII.EvenCurrent.Weight.Basic
import UniqueCFT.Conformal.Flow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Differentiate a single rescaled frame entry along a coordinate ray.
At the origin the moving point is multiplied by a vanishing factor, so
only the value of the special map survives in the first derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open QFTInfra.Foundation UniqueCFT UniqueCFT.Observation UniqueCFT.Radial
open StressTensor.IsingIII.RadialSpin.Odd
open Function (update)

/-- Infinitesimal change of a frame entry, including the scalar weight. -/
def frameRate (x : Point 2) (a i j : Fin 3) : ℝ :=
  2 * (x i * axis a j - axis a i * x j - x a * (if i = j then 1 else 0))

theorem hasDerivAt_frameEntry (x : Point 2) (a i j : Fin 3) :
    HasDerivAt (fun t : ℝ => specialDenom (t • axis a) x * localFrame (t • axis a) x i j)
      (frameRate x a i j) 0 := by
  have hp : 0 < specialDenom ((0 : ℝ) • axis a) x := by simp [specialDenom, sqLength]
  have hd := hasDerivAt_specialDenom hp
  have hm := hasDerivAt_pi.mp (hasDerivAt_specialMap hp) i
  have ht := hasDerivAt_id' (0 : ℝ)
  have hl := (((ht.mul_const (axis a i)).mul_const (x j)).const_mul 2).const_sub
    (if i = j then 1 else 0)
  have hr := (hm.fun_mul ((ht.mul_const (axis a j)).fun_sub
    ((ht.pow 2).mul_const (x j)))).const_mul 2
  simp only [localFrame, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sqLength_smul, axis_sqLength, mul_one]
  apply (hd.fun_mul (hl.fun_add hr)).congr_deriv
  by_cases hij : i = j <;> simp [hij, frameRate, specialMap, specialDenom, sqLength] <;> ring

/-- Acting on a row leaves a single replacement, a contraction and the
infinitesimal change in the scalar length. -/
theorem frameRate_sum (x : Point 2) (a i : Fin 3) (G : Fin 3 → ℝ) :
    (∑ j, frameRate x a i j * G j) =
      2 * ((x i * G a - if i = a then ∑ j, x j * G j else 0) - x a * G i) := by
  have he : (∑ j, axis a j * G j) = G a := by
    simp only [axis, Pi.single_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  have hd : (∑ j, (if i = j then 1 else 0) * G j) = G i := by
    simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  simp only [frameRate, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, he, hd]
  simp only [axis, Pi.single_apply, ite_mul, one_mul, zero_mul]

end StressTensor.IsingIII.EvenCurrent
end
