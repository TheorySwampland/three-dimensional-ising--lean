module

public import UniqueCFT.Lattice.Mixing.Ratio
import UniqueCFT.Lattice.BubbleFinal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For any fixed inner radius the susceptibility density ratio
decays strictly faster than the reciprocal outer radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Mixing

open Filter MeasureTheory UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)
open scoped Topology

/-- Strict sliding powers at an integer separation suffice, with the
inner radius independent of the mesh. -/
theorem density_small (ν : CriticalState) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ) * (density ν n / density ν r)) atTop (𝓝 0) := by
  obtain ⟨p, m, A, hp, _, _, hA, hq⟩ := UniqueCFT.TwoPoint.axial_sliding_power ν
  obtain ⟨C, hC, hc⟩ := exists_density_ratio_axial ν
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - p)) atTop (𝓝 0) := by
    rw [← neg_sub]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  have hu := ht.const_mul (C * A * (r : ℝ) ^ p)
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop r] with n hn
    exact mul_nonneg (Nat.cast_nonneg n)
      (div_nonneg (density_pos ν (hr.trans_le hn)).le (density_pos ν hr).le)
  filter_upwards [eventually_ge_atTop r] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hr.trans_le hn)
  have h := (hq r n (by exact_mod_cast hr) (by exact_mod_cast hn)).2
  rw [Nat.floor_natCast, Nat.floor_natCast] at h
  refine (mul_le_mul_of_nonneg_left ((hc r n hr (hr.trans_le hn)).trans
    (mul_le_mul_of_nonneg_left h hC.le)) hn'.le).trans_eq ?_
  rw [Real.div_rpow (Nat.cast_nonneg r) hn'.le, Real.rpow_sub hn', Real.rpow_one]
  ring
end StressTensor.IsingIII.Covariance.Template.Mixing
end
