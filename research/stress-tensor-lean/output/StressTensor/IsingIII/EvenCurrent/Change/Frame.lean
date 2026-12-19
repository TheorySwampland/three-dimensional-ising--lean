module

public import StressTensor.IsingIII.EvenCurrent.Weight.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Basic
import Mathlib.Tactic.Ring

/-! Algebra of the transformed flux density. Orthogonality removes the
two contracted frame indices. The volume factor then leaves one power
of the denominator for each free Cartesian index. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology

private theorem power_cancel {d : ℝ} (hd : 0 < d) (m : ℕ) :
    d ^ (-(3 : ℝ)) * (d ^ ((m : ℝ) + 2) * d) = d ^ m := by
  calc
    _ = d ^ (-(3 : ℝ)) * (d ^ ((m : ℝ) + 2) * d ^ (1 : ℝ)) := by rw [Real.rpow_one]
    _ = d ^ (-(3 : ℝ) + ((m : ℝ) + 2 + 1)) := by
      rw [← Real.rpow_add hd ((m : ℝ) + 2) 1, ← Real.rpow_add hd]
    _ = _ := by rw [show -(3 : ℝ) + ((m : ℝ) + 2 + 1) = m by ring, Real.rpow_natCast]

/-- Contract the transported vector and gradient, including the volume density. -/
theorem frame_flux {b x : Point 2} (hx : 0 < specialDenom b x) {m : ℕ}
    (v : Rank.Index m) (U : Fin 3 → Rank.Index m → ℝ) (p : Fin 3 → ℝ) :
    specialDenom b x ^ (-(3 : ℝ)) *
      (∑ k, (specialDenom b x ^ ((m : ℝ) + 2) * ∑ j, localFrame b x k j *
        ∑ w, (∏ a, localFrame b x (v a) (w a)) * U j w) *
        (specialDenom b x * ∑ i, localFrame b x k i * p i)) =
      ∑ i, (∑ w, frameWeight b x v w * U i w) * p i := by
  let d := specialDenom b x
  let A := localFrame b x
  let u (j : Fin 3) := ∑ w : Rank.Index m, (∏ a, A (v a) (w a)) * U j w
  have ho : A.mulVec u ⬝ᵥ A.mulVec p = u ⬝ᵥ p := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      show A.transpose * A = 1 from localFrame_orthogonal hx, Matrix.one_mulVec]
  have he : (∑ k, (d ^ ((m : ℝ) + 2) * A.mulVec u k) * (d * A.mulVec p k)) =
      (d ^ ((m : ℝ) + 2) * d) * (u ⬝ᵥ p) := by
    rw [← ho, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  change d ^ (-(3 : ℝ)) *
    (∑ k, (d ^ ((m : ℝ) + 2) * A.mulVec u k) * (d * A.mulVec p k)) = _
  rw [he, ← mul_assoc, power_cancel hx, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  unfold u
  rw [Finset.mul_sum]
  simp only [frameWeight, Finset.prod_mul_distrib, Fin.prod_const, mul_assoc, A]

end StressTensor.IsingIII.EvenCurrent
