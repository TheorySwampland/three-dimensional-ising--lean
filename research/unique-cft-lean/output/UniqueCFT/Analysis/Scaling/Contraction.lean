module

public import UniqueCFT.Analysis.Scaling.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contraction in the original norm

For the stable component, a single compact step makes the pointwise
estimate uniform. On the expanding modes the sum of the inverse powers
times the projection norms tends to zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling.Resolution

open Filter Finset Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {s T : Finset ℝ} {r : ℝ} (D : Resolution A s)

theorem stable_contract [CompleteSpace E] (hA : IsCompactOperator A) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ‖(A^n) (D.remainder x)‖ ≤ 1/2*‖D.remainder x‖ := by
  obtain ⟨K,hK,hc⟩ := hA.image_closedBall_subset_compact 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_compact_zero
    (T := fun n : ℕ => (A^n).comp D.remainder) D.fade hK (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop (N+1)] with m hm x
  cases m with
  | zero => omega
  | succ n =>
    have hl : ‖(A^n).comp D.remainder ∘L A‖ ≤ 1/2 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
      intro y hy
      exact (hN n (by omega) (A y) (hc (Set.mem_image_of_mem A
        (show y ∈ closedBall (0:E) 1 by rw [mem_closedBall,dist_zero_right,hy])))).le
    have hu := ContinuousLinearMap.le_of_opNorm_le _ hl (D.remainder x)
    simpa only [ContinuousLinearMap.comp_apply,D.remainder_comm,D.remainder_id,
      pow_succ,mul_apply_eq_comp] using hu

theorem mode_pow (hr : r ∈ s) (x : E) (n : ℕ) :
    D.mode r ((A^n) x) = r^n • D.mode r x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,D.comm r hr,ih,map_smul,D.eigen r hr,pow_succ,smul_smul]

theorem mode_bound (hr : r ∈ s) (x : E) (n : ℕ) :
    ‖D.mode r x‖ ≤ (r⁻¹)^n * ‖D.mode r‖ * ‖(A^n) x‖ := by
  have hp := zero_lt_one.trans_le (D.lower _ hr)
  have he : (r⁻¹)^n • D.mode r ((A^n) x) = D.mode r x := by
    rw [D.mode_pow hr,smul_smul,← mul_pow, inv_mul_cancel₀ hp.ne',one_pow,one_smul]
  rw [← he,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((D.mode r).le_opNorm _) (by positivity)

theorem expand_bound (hT : T ⊆ s) (x : E) (n : ℕ) :
    ‖D.project T x‖ ≤ (∑ r ∈ T, (r⁻¹)^n * ‖D.mode r‖) * ‖(A^n) x‖ := by
  rw [D.project_apply,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hr => D.mode_bound (hT hr) x n)

theorem unstable_contract (hT : T ⊆ s) (hp : ∀ r ∈ T, 1 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ‖D.project T x‖ ≤ 1/2*‖(A^n) (D.project T x)‖ := by
  have ht : Tendsto (fun n : ℕ => ∑ r ∈ T, (r⁻¹)^n * ‖D.mode r‖) atTop (𝓝 0) := by
    have hh (r : ℝ) (hr : r ∈ T) : Tendsto (fun n : ℕ => (r⁻¹)^n * ‖D.mode r‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (zero_le_one.trans (hp _ hr).le))
        (inv_lt_one_of_one_lt₀ (hp _ hr))).mul_const ‖D.mode r‖
    simpa only [sum_const_zero] using tendsto_finsetSum T hh
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn x
  have hb := D.expand_bound hT (D.project T x) n
  rw [D.image_of_subset hT (Subset.refl T)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

end UniqueCFT.Scaling.Resolution
end
