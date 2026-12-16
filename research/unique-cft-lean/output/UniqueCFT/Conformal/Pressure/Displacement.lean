module

public import UniqueCFT.Conformal.Pressure.DisplacementLimit
public import UniqueCFT.Conformal.Pressure.Average.Convex
import Mathlib.Tactic.Positivity

/-! Real translation estimates on the full energy form domain.
For an interval of length `t`, the mixed heat coefficient of the vector
and its forward average gives the squared displacement divided by `t`.
Positivity with a small imaginary perturbation gives a vanishing bound
at zero. No square-integrability of the generator is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Displacement Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

theorem cost_average_tendsto (v : H) :
    Tendsto (fun t => cost A (average U t v)) (𝓝[>] 0) (𝓝 (cost A v)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    unfold cost at hb
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hb
    obtain ⟨hp, he⟩ := lt_iSup_iff.mp hu
    have ht : Tendsto (fun t => rate A (average U t v) u) (𝓝[>] 0) (𝓝 (rate A v u)) :=
      ENNReal.tendsto_ofReal
        (((loss_continuous A u).continuousAt.tendsto.comp (average_tendsto h v)).div_const u)
    filter_upwards [ht.eventually (lt_mem_nhds he)] with t ht
    exact ht.trans_le (rate_le_cost _ _ hp)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (cost_average_le h ht v).trans_lt hb

variable {v : H} (hv : cost A v ≠ ⊤)
include hv

private theorem average_rate_le {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    loss A (average U t v) u / u ≤ (cost A v).toReal := by
  have he := cost_average_le h ht v
  exact (real_rate_le h (ne_top_of_le_ne_top hv he) hu).trans (ENNReal.toReal_mono hv he)

theorem shift_le {t : ℝ} (ht : 0 ≤ t) :
    ‖U t v - v‖ ^ 2 ≤ 2 * t * (cost A v).toReal := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [U.zero]
    change ‖v - v‖ ^ 2 ≤ 2 * 0 * _
    simp
  have hb : ‖U t v - v‖ ^ 2 / t ≤ 2 * (cost A v).toReal := by
    apply le_of_tendsto (cross_limit h ht v)
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [two_mul]
    exact (cross_le h hu v _).trans
      (add_le_add (real_rate_le h hv hu) (average_rate_le h hv ht hu))
  rw [mul_right_comm]
  exact (div_le_iff₀ ht).mp hb

private theorem shift_deficit {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (a : ℝ) :
    a * (‖U t v - v‖ ^ 2 / t) + loss A (v + average U t v) s / s ≤
      (4 + a^2) * (cost A v).toReal := by
  apply le_of_tendsto (((cross_limit h ht v).const_mul a).add_const _)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hs)] with u hu hus
  have hp : 0 < u := hu
  have he := real_rate_anti h (v + average U t v) hp (show u < s from hus).le
  refine (add_le_add le_rfl he).trans ((cross_deficit h hp v _ a).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left (real_rate_le h hv hp) zero_le_two
  have h₂ := mul_le_mul_of_nonneg_left (average_rate_le h hv ht hp)
    (show 0 ≤ 2 + a ^ 2 by positivity)
  linarith only [h₁, h₂]

theorem shift_vanish :
    Tendsto (fun t : ℝ => ‖U t v - v‖ ^ 2 / t) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb.trans_le (div_nonneg (sq_nonneg _) (show 0 < t from ht).le)
  intro δ hδ
  obtain ⟨a, ha, had⟩ := exists_pos_mul_lt hδ (cost A v).toReal
  have hh : (4 + a^2) * (cost A v).toReal - a * δ < 4 * (cost A v).toReal := by
    linarith only [mul_lt_mul_of_pos_left had ha]
  obtain ⟨s, hs, hl⟩ := ((eventually_mem_nhdsWithin).and
    ((diagonal_limit h hv).eventually (lt_mem_nhds hh))).exists
  filter_upwards [self_mem_nhdsWithin, (sum_limit h v s).eventually (lt_mem_nhds hl)]
    with t ht hm
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [shift_deficit h hv ht hs a, hm]

end UniqueCFT.Entropy.Pressure
end
