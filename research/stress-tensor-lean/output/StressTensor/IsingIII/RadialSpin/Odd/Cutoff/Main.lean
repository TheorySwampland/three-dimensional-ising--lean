module

public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Reflection
import StressTensor.Charge.Window.Bump
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Linarith

/-! Construct a compact real test by composing a smooth bump with
the squared Euclidean radius. Both transitions of the bump lie
strictly inside the prescribed annulus. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open StressTensor.Charge.Window (radius_square_smooth cutoff cutoff_compact)

theorem exists_cutoff : ∃ χ : RealTest, Cutoff χ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/32, 3/64, by norm_num, by norm_num⟩
  let f := fun x : Point 2 => b (radius x ^ 2)
  have ho (s : ℝ) (hs : 4 ≤ |s|) : b s = 0 := by
    apply b.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    exact le_trans (show b.rOut ≤ 4 by norm_num [b]) hs
  have hc : HasCompactSupport f := by
    have he : f = cutoff b 1 := by
      funext x
      simp only [f, cutoff, inv_one, one_smul]
    rw [he]
    exact cutoff_compact ho one_pos
  have hd : ContDiff ℝ ∞ f := b.contDiff.comp radius_square_smooth
  refine ⟨hc.toSchwartzMap hd, hc, ?_, ?_, ?_⟩
  · intro x hx
    have he : radius x ^ 2 < b.rIn := by
      change radius x ^ 2 < 1/32
      nlinarith [show 0 ≤ radius x from Real.sqrt_nonneg _]
    filter_upwards [(radius_square_smooth.continuous.tendsto x).eventually_lt_const he] with y hy
    exact b.one_of_mem_closedBall (x := radius y ^ 2) (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      exact hy.le)
  · intro x hx
    have he : b.rOut < radius x ^ 2 := by
      change 3/64 < radius x ^ 2
      nlinarith
    filter_upwards [(radius_square_smooth.continuous.tendsto x).eventually_const_lt he] with y hy
    exact b.zero_of_le_dist (x := radius y ^ 2) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hy.le)
  · intro x y h
    change b (radius x ^ 2) = b (radius y ^ 2)
    rw [h]

end StressTensor.IsingIII.RadialSpin.Odd
