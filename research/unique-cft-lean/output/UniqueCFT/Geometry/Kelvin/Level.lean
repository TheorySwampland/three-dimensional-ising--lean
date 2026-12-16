module

public import UniqueCFT.Geometry.Kelvin.BallAt
public import UniqueCFT.Analysis.FirstOrderSum
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A regular level has a continuous unit normal, uniformly
transverse near each of its points. First-order estimates on the
enclosing compact ball provide a common quadratic remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Metric Filter InnerProductSpace
open scoped Topology

variable {f : ℂ → ℝ} {q p n : ℂ}

theorem dot_inner (n z : ℂ) : dot n z = inner ℝ n z := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  rfl

theorem dot_self (n : ℂ) : dot n n = ‖n‖^2 := by rw [dot_inner,real_inner_self_eq_norm_sq]

def levelNormal (f : ℂ → ℝ) (p : ℂ) := ‖gradient f p‖⁻¹ • gradient f p

theorem levelNormal_unit (hp : 0 < ‖gradient f p‖) : ‖levelNormal f p‖ = 1 := by
  rw [levelNormal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem levelNormal_dot (hp : 0 < ‖gradient f p‖) (v : ℂ) :
    ‖gradient f p‖ * dot (levelNormal f p) v = fderiv ℝ f p v := by
  rw [levelNormal,dot_smul_left,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,
    dot_inner,inner_gradient_left]

theorem levelNormal_near (hf : ContDiff ℝ 2 f) (hq : fderiv ℝ f q ≠ 0) :
    0 < ‖gradient f q‖ ∧ ∀ᶠ p in 𝓝 q,
      ‖gradient f q‖/2 < ‖gradient f p‖ ∧ 1/2 < dot (levelNormal f p) (levelNormal f q) := by
  have hp : 0 < ‖gradient f q‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hq
  have hc : Continuous (gradient f) :=
    (toDual ℝ ℂ).symm.continuous.comp (hf.continuous_fderiv (by norm_num))
  have hn : ContinuousAt (levelNormal f) q :=
    (hc.norm.continuousAt.inv₀ hp.ne').smul hc.continuousAt
  have hh : ContinuousAt (fun p => dot (levelNormal f p) (levelNormal f q)) q := by
    simp only [dot_inner]
    exact hn.inner continuousAt_const
  have ht : (1:ℝ)/2 < dot (levelNormal f q) (levelNormal f q) := by
    rw [dot_self,levelNormal_unit hp]
    norm_num
  exact ⟨hp,(hc.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hp))).and
    (hh.eventually (lt_mem_nhds ht))⟩

theorem level_estimate (hf : ContDiff ℝ 2 f) (q : ℂ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ FirstOrder f (closedBall q r) C := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp (by rw [one_add_one_eq_two]; exact hf)).2.2
  obtain ⟨L,hL⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall q r) (isCompact_closedBall q r)
  obtain ⟨B,hB⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn hd.continuous.continuousOn
  have h0 : 0 ≤ max B (L:ℝ) := L.coe_nonneg.trans (le_max_right _ _)
  refine ⟨_,h0,FirstOrder.of_variation (convex_closedBall q r) h0
    (hf.differentiable (by norm_num)) (fun x hx => (hB x hx).trans (le_max_left _ _)) ?_⟩
  exact fun x hx y hy => (hL.dist_le_mul y hy x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end UniqueCFT.Geometry.Kelvin
end
