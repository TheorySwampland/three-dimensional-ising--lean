module

public import UniqueCFT.Analysis.Rigidity.Residual
public import UniqueCFT.Analysis.Rigidity.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Growth of the actual displacement and the gain of the reduced
center potential under the perturbed step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E → E} {q : E} (M : Germ T q) (g : Gauge M.split)

theorem f_le (y : E) : M.f y ≤ M.v g y :=
  (le_add_of_nonneg_right (g.nonneg _)).trans (le_add_of_nonneg_right (g.nonneg _))

theorem drift_growth : ∀ᶠ y in 𝓝 q, M.f (T y) ≤ 3 * M.v g y := by
  have h := small_diff M.drift_derivative (M.coordinate_limit.comp M.gap_limit)
    M.coordinate_limit zero_lt_one
  filter_upwards [h,M.center_bound g zero_lt_one] with y h₁ h₂
  rw [one_mul] at h₁ h₂
  have h₃ : M.f (T y) ≤ ‖M.coordinate (T y)-M.coordinate y‖ + M.f y :=
    (norm_le_norm_sub_add _ (M.drift (M.coordinate y))).trans (add_le_add h₁ le_rfl)
  have h₄ : ‖M.coordinate (T y)-M.coordinate y‖ ≤ M.v g y + M.f y :=
    (norm_le_norm_sub_add _ (M.drift (M.coordinate y))).trans (add_le_add h₂ le_rfl)
  linarith only [h₃,h₄,M.f_le g y]

def K := 3 + g.factor * ((1 + ‖M.A‖) * 2)

omit [CompleteSpace E] in
theorem K_large : 3 ≤ M.K g :=
  le_add_of_nonneg_right (mul_nonneg g.factor_nonneg (by positivity))

theorem growth : ∀ᶠ y in 𝓝 q, M.v g (T y) ≤ M.K g * M.v g y := by
  filter_upwards [M.drift_growth g,M.linear_error zero_lt_one,M.speed g] with y hf he hy
  have hz : ‖T (T y) - T y‖ ≤ (1 + ‖M.A‖) * (2 * M.v g y) := by
    refine (norm_le_norm_sub_add _ (M.A (T y-y))).trans ?_
    rw [add_mul]
    exact add_le_add (he.trans (mul_le_mul_of_nonneg_left hy zero_le_one))
      ((M.A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  have hsu : M.s g (T y) + M.u g (T y) ≤ g.factor * ((1 + ‖M.A‖) * (2 * M.v g y)) :=
    (g.transverse_le _).trans (mul_le_mul_of_nonneg_left hz g.factor_nonneg)
  change M.f (T y) + M.s g (T y) + M.u g (T y) ≤ _
  rw [add_assoc,K,add_mul,mul_assoc g.factor,mul_assoc (1 + ‖M.A‖)]
  exact add_le_add hf hsu

variable (H : Center M.drift)

theorem potential_slope :
    ∀ᶠ y in 𝓝 q, |H.H (M.coordinate y)| ^ H.p ≤ H.b * M.v g y := by
  filter_upwards [M.coordinate_limit.eventually H.slope] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_left (M.f_le g y) H.slope_pos.le)

theorem potential_bound : ∀ᶠ y in 𝓝 q, |H.H (M.coordinate y)| ≤ 1 := by
  have h := M.f_limit.const_mul H.b
  rw [mul_zero] at h
  filter_upwards [M.coordinate_limit.eventually H.slope,h.eventually_lt_const zero_lt_one]
    with y hs hy
  by_contra! hn
  exact (hs.trans_lt hy).not_ge (Real.one_le_rpow hn.le (by linarith only [H.half]))

theorem potential_gain {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 q,
      H.a * (M.f y)^2 - ε * (M.v g y)^2 ≤ H.H (M.coordinate (T y)) - H.H (M.coordinate y) := by
  let δ := min 1 (ε/H.L)
  have hd : 0 < δ := lt_min zero_lt_one (div_pos he H.cost_pos)
  have hc : H.L * δ^2 ≤ ε := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le
      (show δ ≤ 1 from min_le_left _ _)) H.cost_pos.le).trans
      ((le_div_iff₀' H.cost_pos).mp (min_le_right _ _))
  have hh := M.coordinate_limit.prodMk_nhds (M.coordinate_limit.comp M.gap_limit)
  filter_upwards [hh.eventually H.gain,M.center_bound g hd] with y h hy
  refine le_trans (sub_le_sub_left ?_ _) h
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) H.cost_pos.le).trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end UniqueCFT.Rigidity.Germ
end
