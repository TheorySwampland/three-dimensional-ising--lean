module

public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the outer cutoff lives in its transition
annulus. A vector field of quadratic growth therefore costs just
one power of the radius after differentiation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Cutoff

open Filter Metric
open scoped Topology

variable {ζ : Vector → ℝ} {s S B : ℝ}

theorem normal_inside (h : Cutoff ζ s) {z : Vector} (hz : ‖z‖ ≤ 1) :
    fderiv ℝ ζ z = 0 := by
  have hf := h.smooth.continuous_fderiv (by simp)
  have hc : closure (ball (0 : Vector) 1) ⊆ {x | fderiv ℝ ζ x = 0} := by
    refine closure_minimal ?_ (isClosed_eq hf continuous_const)
    intro x hx
    have ht : ζ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact h.one y (mem_ball_zero_iff.mp hy).le
    change fderiv ℝ ζ x = 0
    rw [ht.fderiv_eq]
    simp
  rw [closure_ball _ one_ne_zero] at hc
  exact hc (mem_closedBall_zero_iff.mpr hz)

theorem normal_outside (h : Cutoff ζ s) {z : Vector} (hz : s < ‖z‖) :
    fderiv ℝ ζ z = 0 := by
  have ht : ζ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact h.zero y hy
  rw [ht.fderiv_eq]
  simp

theorem normal_inside_scaled (h : Cutoff ζ s) (hs : 0 < S) {z : Vector} (hz : ‖z‖ ≤ S) :
    fderiv ℝ ζ (S⁻¹ • z) = 0 := by
  apply h.normal_inside
  rwa [norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hs,mul_one]

theorem normal_bound (h : Cutoff ζ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S B : ℝ) (z w : Vector), 0 < S → 0 ≤ B → ‖w‖ ≤ B*‖z‖^2 →
      ‖fderiv ℝ ζ (S⁻¹ • z) (S⁻¹ • w)‖ ≤ M * B * ‖z‖ := by
  have hf := h.smooth.continuous_fderiv (by simp)
  obtain ⟨D,hd⟩ := hf.bounded_above_of_compact_support (h.compact.fderiv ℝ)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd 0)
  have hs := zero_lt_one.trans_le h.radius
  refine ⟨D*s,by positivity,?_⟩
  intro S B z w hS hB hw
  by_cases hz : s < ‖S⁻¹ • z‖
  · rw [h.normal_outside hz,zero_apply,norm_zero]
    positivity
  have ha : S⁻¹ * ‖z‖ ≤ s := by
    rw [←norm_smul_of_nonneg (by positivity : 0 ≤ S⁻¹)]
    exact le_of_not_gt hz
  refine ((fderiv ℝ ζ (S⁻¹ • z)).le_opNorm _).trans ?_
  rw [norm_smul_of_nonneg (by positivity)]
  calc
    _ ≤ D * (S⁻¹ * (B*‖z‖^2)) := mul_le_mul (hd _) (mul_le_mul_of_nonneg_left hw
      (by positivity)) (by positivity) hD
    _ = D * (S⁻¹ * ‖z‖) * B * ‖z‖ := by ring
    _ ≤ D * s * B * ‖z‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hD) hB) (norm_nonneg _)

end UniqueCFT.Rigidity.Profile.Cutoff
end
