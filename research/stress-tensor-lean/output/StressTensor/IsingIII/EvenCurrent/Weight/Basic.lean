module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import UniqueCFT.Observation.MaskFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The Cartesian weight of the transported frame. Each slot carries
one copy of the inverse local length and the corresponding frame entry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open QFTInfra.Foundation UniqueCFT UniqueCFT.Observation UniqueCFT.Radial
open StressTensor.IsingIII.RadialSpin.Odd
open Function (update)

variable {m : ℕ}

/-- Tensor product of the rescaled frame entries, including rank zero. -/
def frameWeight (b x : Point 2) (v w : Rank.Index m) : ℝ :=
  ∏ k, specialDenom b x * localFrame b x (v k) (w k)

theorem frameEntry_zero (x : Point 2) (i j : Fin 3) :
    specialDenom 0 x * localFrame 0 x i j = if i = j then 1 else 0 := by
  simp [specialDenom, localFrame, sqLength, Matrix.one_apply]

theorem frameWeight_zero (x : Point 2) (v w : Rank.Index m) :
    frameWeight 0 x v w = if v = w then 1 else 0 := by
  simp only [frameWeight, frameEntry_zero, Fintype.prod_ite_zero, Finset.prod_const_one,
    ← funext_iff]

theorem frameWeight_sum_zero (x : Point 2) (v : Rank.Index m) (F : Rank.Index m → ℝ) :
    (∑ w, frameWeight 0 x v w * F w) = F v := by
  simp only [frameWeight_zero, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

/-- Both the parameter and the spatial coordinate vary in this derivative. -/
theorem contDiffAt_frameWeight {b x : Point 2} (h : 0 < specialDenom b x)
    (v w : Rank.Index m) :
    ContDiffAt ℝ 1 (fun z : Point 2 × Point 2 => frameWeight z.1 z.2 v w) (b, x) := by
  have hd : ContDiffAt ℝ 1 (fun z : Point 2 × Point 2 => specialDenom z.1 z.2) (b, x) := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  have hs : ContDiffAt ℝ 1 (fun z : Point 2 × Point 2 => specialMap z.1 z.2) (b, x) := by
    unfold specialMap
    exact (hd.inv h.ne').smul (by unfold sqLength dotProduct; fun_prop)
  unfold frameWeight
  refine contDiffAt_prod fun k _ => hd.mul ?_
  simp only [localFrame, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hi := contDiffAt_pi.mp hs (v k)
  unfold sqLength dotProduct
  fun_prop

end StressTensor.IsingIII.EvenCurrent
end
