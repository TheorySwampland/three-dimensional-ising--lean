module

public import UniqueCFT.Entropy.SweepArm
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two directions of the dyadic telescoping identity. The limit
at infinity is obtained from the same finite-arm law, with no assumption
about a derivative of the measured contact at positive lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open Filter
open scoped Topology

variable {d : ℝ → ℝ → ℝ} {g a : ℝ}

def armSecant (d : ℝ → ℝ → ℝ) (a : ℝ) := armLimit d a / a
def equalArm (d : ℝ → ℝ → ℝ) (a : ℝ) := d a a / (2*a)

theorem equalArm_nonneg (h : ArmLaw d g) (ha : 0 < a) :
    0 ≤ equalArm d a :=
  div_nonneg (h.nonneg a a ha.le ha.le) (by positivity)

theorem equalArm_eq (h : ArmLaw d g) (ha : 0 < a) :
    equalArm d a = armSecant d a - armSecant d (2*a) := by
  rw [equalArm,h.defect ha.le ha.le,← two_mul a,armSecant,armSecant]
  field_simp
  ring

theorem tendsto_half_length (ha : 0 < a) :
    Tendsto (fun i : ℕ => (2⁻¹:ℝ)^i * a) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => mul_pos (by positivity) ha⟩
  simpa only [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).mul_const a)

theorem dyadic_large_sum (h : ArmLaw d g) (ha : 0 < a) (n : ℕ) :
    (∑ i ∈ Finset.range n, equalArm d (2^i * a)) =
      armSecant d a - armSecant d (2^n * a) := by
  have he (i : ℕ) : equalArm d (2^i * a) =
      armSecant d (2^i * a) - armSecant d (2^(i+1) * a) := by
    rw [equalArm_eq h (by positivity),pow_succ',mul_assoc]
  simp_rw [he]
  simpa only [pow_zero,one_mul] using Finset.sum_range_sub'
    (fun i => armSecant d (2^i * a)) n

theorem dyadic_small_sum (h : ArmLaw d g) (ha : 0 < a) (n : ℕ) :
    (∑ i ∈ Finset.range n, equalArm d ((2⁻¹:ℝ)^(i+1) * a)) =
      armSecant d ((2⁻¹:ℝ)^n * a) - armSecant d a := by
  have he (i : ℕ) : equalArm d ((2⁻¹:ℝ)^(i+1) * a) =
      armSecant d ((2⁻¹:ℝ)^(i+1) * a) - armSecant d ((2⁻¹:ℝ)^i * a) := by
    rw [equalArm_eq h (by positivity),pow_succ',mul_assoc, mul_inv_cancel_left₀ (by norm_num)]
  simp_rw [he]
  simpa only [pow_zero,one_mul] using Finset.sum_range_sub
    (fun i => armSecant d ((2⁻¹:ℝ)^i * a)) n

theorem dyadic_large (h : ArmLaw d g) (ha : 0 < a) :
    HasSum (fun i : ℕ => equalArm d (2^i * a)) (armSecant d a) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => equalArm_nonneg h (by positivity)) _).mpr
  simp_rw [dyadic_large_sum h ha]
  have ht := h.no_linear_tail.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const ha)
  simpa only [sub_zero,armSecant,Function.comp_apply] using ht.const_sub (armSecant d a)

theorem dyadic_small (h : ArmLaw d g) (ha : 0 < a) :
    HasSum (fun i : ℕ => equalArm d ((2⁻¹:ℝ)^(i+1) * a)) (armSlope d - armSecant d a) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => equalArm_nonneg h (by positivity)) _).mpr
  simp_rw [dyadic_small_sum h ha]
  exact (h.tendsto_slope.comp (tendsto_half_length ha)).sub_const _

/-- Every equal-arm reading accounts for an exact portion of the slope.
Both tails vanish separately. -/
theorem dyadic_total (h : ArmLaw d g) (ha : 0 < a) :
    HasSum (fun i : ℤ => equalArm d (2^i * a)) (armSlope d) := by
  have hu : HasSum (fun i : ℕ => equalArm d (2^(-(↑i+1 : ℤ)) * a))
      (armSlope d - armSecant d a) := by
    simpa only [← Nat.cast_add_one,zpow_neg,zpow_natCast,inv_pow] using dyadic_small h ha
  have hl : HasSum (fun i : ℕ => equalArm d (2^(↑i : ℤ) * a)) (armSecant d a) := by
    simpa only [zpow_natCast] using dyadic_large h ha
  simpa only [add_sub_cancel] using
    (HasSum.of_nat_of_neg_add_one (f := fun i : ℤ => equalArm d (2^i * a)) hl hu)

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
