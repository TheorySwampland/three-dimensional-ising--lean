module

public import UniqueCFT.Analysis.Rigidity.Drift
public import UniqueCFT.Analysis.Rigidity.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Joint one-step estimates for the nonlinear residual in the local
coordinates supplied by the strict inverse theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E → E} {q : E} (M : Germ T q) (g : Gauge M.split)

def s (y : E) := g.size (M.split.stable (T y-y))

def u (y : E) := g.size (M.split.unstable (T y-y))

def f (y : E) := ‖M.drift (M.coordinate y)‖

def v (y : E) := M.f y + M.s g y + M.u g y

theorem nonneg (y : E) : 0 ≤ M.v g y :=
  add_nonneg (add_nonneg (norm_nonneg _) (g.nonneg _)) (g.nonneg _)

theorem transverse (y : E) :
    ‖M.split.stable (T y-y)‖ + ‖M.split.unstable (T y-y)‖ ≤ M.v g y :=
  (add_le_add (g.lower _) (g.lower _)).trans
    (add_le_add (le_add_of_nonneg_left (norm_nonneg _)) le_rfl)

include M in
omit [CompleteSpace E] in
theorem gap_limit : Tendsto T (𝓝 q) (𝓝 q) := by
  simpa only [M.fixed] using M.derivative.continuousAt.tendsto

include M in
omit [CompleteSpace E] in
theorem delta_limit : Tendsto (fun y => T y-y) (𝓝 q) (𝓝 0) := by
  simpa only [sub_self,id_eq] using M.gap_limit.sub (tendsto_id (x := 𝓝 q))

omit [CompleteSpace E] in
theorem s_limit : Tendsto (M.s g) (𝓝 q) (𝓝 0) := by
  have h := (g.regular.comp M.split.stable.continuous).continuousAt.tendsto.comp M.delta_limit
  simp only [Function.comp_def,map_zero,g.zero] at h
  exact h

omit [CompleteSpace E] in
theorem u_limit : Tendsto (M.u g) (𝓝 q) (𝓝 0) := by
  have h := (g.regular.comp M.split.unstable.continuous).continuousAt.tendsto.comp M.delta_limit
  simp only [Function.comp_def,map_zero,g.zero] at h
  exact h

theorem f_limit : Tendsto M.f (𝓝 q) (𝓝 0) := by
  have h := M.drift_limit.norm
  rw [norm_zero] at h
  exact h

theorem v_limit : Tendsto (M.v g) (𝓝 q) (𝓝 0) := by
  have h := (M.f_limit.add (M.s_limit g)).add (M.u_limit g)
  rw [add_zero,add_zero] at h
  exact h

theorem center_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 q, ‖M.coordinate (T y) - M.coordinate y - M.drift (M.coordinate y)‖ ≤
      ε * M.v g y := by
  filter_upwards [M.drift_error he] with y hy
  rw [M.component_diff]
  exact hy.trans (mul_le_mul_of_nonneg_left (M.transverse g y) he.le)

theorem speed : ∀ᶠ y in 𝓝 q, ‖T y-y‖ ≤ 2 * M.v g y := by
  filter_upwards [M.center_bound g zero_lt_one] with y hy
  rw [M.component_diff,one_mul] at hy
  have hb : ‖M.split.center (T y-y)‖ ≤ M.v g y + M.f y :=
    (norm_le_norm_sub_add (M.component y) (M.drift (M.coordinate y))).trans
      (add_le_add hy le_rfl)
  let z := T y-y
  have ha : ‖z‖ ≤ ‖M.split.stable z‖ + ‖M.split.center z‖ + ‖M.split.unstable z‖ := by
    simpa only [M.split.sum z] using
      ((norm_add_le (M.split.stable z + M.split.center z) (M.split.unstable z)).trans
        (add_le_add (norm_add_le _ _) le_rfl))
  have hs : ‖M.split.stable z‖ ≤ M.s g y := g.lower _
  have hu : ‖M.split.unstable z‖ ≤ M.u g y := g.lower _
  change ‖z‖ ≤ _
  change ‖M.split.center z‖ ≤ _ at hb
  unfold v at hb ⊢
  linarith only [ha,hb,hs,hu]

omit [CompleteSpace E] in
theorem linear_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 q, ‖T (T y) - T y - M.A (T y-y)‖ ≤ ε * ‖T y-y‖ :=
  (M.gap_limit.prodMk_nhds tendsto_id).eventually (M.derivative.isLittleO.def he)

theorem perturb {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 q, g.factor * ‖T (T y) - T y - M.A (T y-y)‖ ≤ ε * M.v g y := by
  have hh : 0 < 2 * g.factor + 1 := by have := g.factor_nonneg; positivity
  let δ := ε / (2*g.factor+1)
  have hd : 0 < δ := div_pos he hh
  have hc : g.factor * (δ * 2) ≤ ε := by
    have h : (2*g.factor+1) * δ = ε := mul_div_cancel₀ ε hh.ne'
    linarith only [h,hd]
  filter_upwards [M.speed g,M.linear_error hd] with y hy h
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hy hd.le))
    g.factor_nonneg).trans ?_
  rw [← mul_assoc δ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (M.nonneg g y)

theorem contracting {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 q,
      M.s g (T y) ≤ (1-g.gap) * M.s g y + ε * M.v g y ∧
      M.u g y ≤ (1-g.gap) * M.u g (T y) + ε * M.v g y := by
  filter_upwards [M.perturb g he] with y hy
  exact ⟨(g.stable_error _ _).trans (add_le_add le_rfl hy),
    (g.unstable_error _ _).trans (add_le_add le_rfl hy)⟩

end UniqueCFT.Rigidity.Germ
end
