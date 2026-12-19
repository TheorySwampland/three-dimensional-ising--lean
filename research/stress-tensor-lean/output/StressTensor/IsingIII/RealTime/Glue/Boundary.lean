module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the integration circle the fourth power of a quadratic cancels a
cubic bound at the imaginary axis. The two resulting endpoint values
are zero regardless of how the original family was defined there. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Glue

open Set Metric Filter MeasureTheory Complex
open scoped Topology ComplexConjugate

variable {r C : ℝ} {F : ℂ → ℂ → ℂ} {z k : ℂ}

/-- Only separate continuity on the integration circle and holomorphy
in the second variable are needed away from its two exceptional points. -/
structure Boundary (F : ℂ → ℂ → ℂ) (r C : ℝ) : Prop where
  pos : 0 < r
  continuous : ∀ k : ℂ, r < k.re →
    ContinuousOn (fun z => F z k) {z | ‖z‖ = r ∧ z.re ≠ 0}
  holomorphic : ∀ z : ℂ, ‖z‖ = r → z.re ≠ 0 →
    DifferentiableOn ℂ (F z) {k | r < k.re}
  bound : ∀ z k : ℂ, ‖z‖ = r → z.re ≠ 0 → r < k.re →
    ‖F z k‖ ≤ C * (|z.re| ^ 3)⁻¹

def weight (r : ℝ) (z : ℂ) := (z^2 + (r : ℂ)^2)^4

theorem weight_holomorphic (r : ℝ) : Differentiable ℂ (weight r) := by
  unfold weight
  fun_prop

theorem weight_ne (hz : ‖z‖ < r) : weight r z ≠ 0 := by
  refine pow_ne_zero _ ?_
  intro h
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_pow, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg
    ((norm_nonneg z).trans hz.le)] at he
  exact ((sq_lt_sq₀ (norm_nonneg z) ((norm_nonneg z).trans hz.le)).mpr hz).ne he

theorem weight_norm (hz : ‖z‖ = r) : ‖weight r z‖ = (2 * r)^4 * |z.re|^4 := by
  have he : z^2 + (r : ℂ)^2 = z * (↑(2 * z.re) : ℂ) := by
    rw [← add_conj, mul_add, mul_conj, normSq_eq_norm_sq, hz, ofReal_pow, sq z]
  rw [weight, norm_pow, he, norm_mul, hz, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos zero_lt_two, mul_pow, mul_pow, mul_pow]
  ring

theorem weight_zero (hz : ‖z‖ = r) (h0 : z.re = 0) : weight r z = 0 := by
  apply norm_eq_zero.mp
  simp [weight_norm hz, h0]

def weighted (r : ℝ) (F : ℂ → ℂ → ℂ) (k z : ℂ) : ℂ := weight r z * F z k

namespace Boundary

variable (b : Boundary F r C)
include b

theorem linear_bound (hz : ‖z‖ = r) (hk : r < k.re) :
    ‖weighted r F k z‖ ≤ ((2*r)^4 * |C|) * |z.re| := by
  by_cases h0 : z.re = 0
  · simp [weighted, weight_zero hz h0, h0]
  rw [weighted, norm_mul, weight_norm hz]
  have h := (b.bound z k hz h0 hk).trans (mul_le_mul_of_nonneg_right
    (le_abs_self C) (by positivity))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  have hp := abs_pos.mpr h0
  field_simp

theorem uniform_bound (hz : ‖z‖ = r) (hk : r < k.re) :
    ‖weighted r F k z‖ ≤ (2*r)^4 * |C| * r :=
  (b.linear_bound hz hk).trans (mul_le_mul_of_nonneg_left
    ((abs_re_le_norm z).trans_eq hz) (by positivity))

theorem continuous_weighted (hk : r < k.re) :
    ContinuousOn (weighted r F k) (sphere 0 r) := by
  intro z hz
  have hnorm : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right] using hz
  by_cases h0 : z.re = 0
  · unfold ContinuousWithinAt
    rw [show weighted r F k z = 0 by rw [weighted, weight_zero hnorm h0, zero_mul]]
    refine squeeze_zero_norm' (a := fun w : ℂ => ((2*r)^4 * |C|) * |w.re|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact b.linear_bound (by simpa only [mem_sphere, dist_zero_right] using hw) hk
    · have ht := (continuous_re.abs.tendsto z).const_mul ((2*r)^4 * |C|)
      simpa only [h0, abs_zero, mul_zero] using ht.mono_left
        (nhdsWithin_le_nhds (s := sphere (0 : ℂ) r))
  refine ((weight_holomorphic r).continuous.continuousWithinAt.mul
    ((b.continuous k hk z ⟨hnorm,h0⟩).mono_of_mem_nhdsWithin ?_))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuous_re.tendsto z).eventually_ne h0)] with w hw he
  exact ⟨by simpa only [mem_sphere, dist_zero_right] using hw, he⟩

theorem holomorphic_weighted (hz : ‖z‖ = r) :
    DifferentiableOn ℂ (fun k => weighted r F k z) {k | r < k.re} := by
  by_cases h0 : z.re = 0
  · simp only [weighted, weight_zero hz h0, zero_mul]
    exact differentiableOn_const _
  exact (b.holomorphic z hz h0).const_mul _

end Boundary
end StressTensor.IsingIII.RealTime.Glue
end
