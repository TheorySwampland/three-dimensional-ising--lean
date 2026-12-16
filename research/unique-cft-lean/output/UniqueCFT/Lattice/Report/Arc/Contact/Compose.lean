module

public import UniqueCFT.Analysis.Rigidity.Profile.Decay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A contact error decaying faster than every mesh power still
vanishes after both marked transfers are iterated at the outer scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open Filter Rigidity.Profile
open scoped Topology

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}

theorem rapid_compose (S : ℕ → X →L[ℝ] Z)
    (hS : ∀ m : ℕ, Tendsto (fun j => (n:ℝ)^(m*j) * ‖S j‖) atTop (𝓝 0))
    (hn : 2 ≤ n) (C : Z →L[ℝ] Z) (T : X →L[ℝ] X) (d i j : ℕ) (x : X) :
    Tendsto (fun k => (C^(k+i+j)) (S (k/(d+1)+i) ((T^(k+i+j)) x))) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (‖C‖*‖T‖) (base_one hn)
  let r (k : ℕ) := k/(d+1)+i
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun p => ?_
    filter_upwards [eventually_ge_atTop (p*(d+1))] with k hk
    exact ((Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr hk).trans (Nat.le_add_right _ _)
  let L := (n:ℝ)^(a*(d+i+j)) * ‖x‖
  have ht := ((hS (a*(d+1))).comp hr).const_mul L
  rw [mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_zero_right]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
  let p := k+i+j
  have hk : p ≤ d+i+j+(d+1)*r k := by
    have hm := Nat.mod_add_div k (d+1)
    have ht : k % (d+1) < d+1 := Nat.mod_lt k (Nat.succ_pos d)
    unfold p r
    rw [Nat.mul_add]
    omega
  have hb : ‖C‖^p * ‖T‖^p ≤ (n:ℝ)^(a*(d+i+j)) * (n:ℝ)^(a*(d+1)*r k) := by
    rw [← mul_pow,← pow_add, mul_assoc a (d+1),← mul_add]
    exact (pow_le_pow_left₀ (by positivity) ha.le p).trans (by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (base_one hn).le (Nat.mul_le_mul_left a hk))
  refine (norm_power C p _).trans ?_
  refine (mul_le_mul_of_nonneg_left (((S (r k)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_power T p x) (norm_nonneg _))) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ ‖S (r k)‖ * ‖x‖ by positivity)) (le_of_eq ?_))
  · ring
  · simp only [Function.comp_apply,L]
    ring

end UniqueCFT.Report.Arc.Contact
end
