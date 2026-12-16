module

public import UniqueCFT.Analysis.Rigidity.Reach
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative descent for a power of a residual. The cost paid by a
potential on such a path gains one extra power of the residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

structure Descent (v : E → ℝ) where
  α : ℝ
  B : ℝ
  pos : 0 < α
  le_one : α ≤ 1
  cost : 0 < B
  step : ∀ᶠ y in 𝓝 (0:E), 0 < v y →
    ∃ᶠ z in 𝓝 y, (v z)^α < (v y)^α ∧ ‖z-y‖ ≤ B*((v y)^α-(v z)^α)

variable [ProperSpace E] {v H : E → ℝ} {K : ℝ}

theorem Descent.charge (d : Descent v) (hv : ∀ x, 0 ≤ v x) (hv₀ : v 0 = 0)
    (hc : ∀ᶠ x in 𝓝 (0:E), ContinuousAt v x)
    (hz : ∀ᶠ x in 𝓝 (0:E), v x = 0 → H x = 0) (hk : 0 ≤ K)
    (hh : ∀ᶠ x in 𝓝 (0:E), ContinuousAt H x ∧
      ∀ᶠ y in 𝓝 x, |H y-H x| ≤ ((K+1)*v x+2*‖y-x‖)*‖y-x‖) :
    ∀ᶠ x in 𝓝 (0:E), |H x| ≤ (K+3)*d.B * (v x)^(1+d.α) := by
  let W (x : E) := (v x)^d.α
  have hw : ∀ᶠ x in 𝓝 (0:E), ContinuousAt W x :=
    hc.mono fun _ h => h.rpow_const (Or.inr d.pos.le)
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hw.and (hz.and (hh.and d.step)))
  have hw₀ : W 0 = 0 := by rw [show W 0 = (v 0)^d.α from rfl,hv₀,Real.zero_rpow d.pos.ne']
  have hu : ContinuousAt (fun x : E => ‖x‖ + d.B * W x) 0 :=
    continuousAt_id.norm.add (continuousAt_const.mul hw.self_of_nhds)
  have ht : ∀ᶠ x in 𝓝 (0:E), ‖x‖ + d.B * W x < r :=
    hu.eventually (eventually_lt_nhds (by simpa only [norm_zero,hw₀,mul_zero,add_zero] using hr))
  filter_upwards [ht,closedBall_mem_nhds (0:E) hr] with x hx hx'
  have hex : |H x| ≤ ((K+3)*v x*d.B)*W x := by
    refine descend d.cost (fun y hy => (h hy).1.continuousWithinAt)
      (fun y hy => (h hy).2.2.1.1.continuousWithinAt)
      (fun y _ => Real.rpow_nonneg (hv y) _) ?_ hx' hx ?_
    · intro y hy he
      apply (h hy).2.1
      exact (hv y).eq_or_lt.resolve_right (fun hpos =>
        (Real.rpow_pos_of_pos hpos d.α).ne' he) |>.symm
    intro y hy hle hy'
    have hw' : 0 < v y := (hv y).lt_of_ne (by
      intro he
      have : W y = 0 := by rw [show W y = (v y)^d.α from rfl,← he,Real.zero_rpow d.pos.ne']
      exact hy'.ne' this)
    have hyx := (Real.rpow_le_rpow_iff (hv y) (hv x) d.pos).mp hle
    have hb := (h (ball_subset_closedBall hy)).2.2
    apply (((hb.2 hw').and_eventually hb.1.2).and_eventually
      (show ∀ᶠ z in 𝓝 y, z ∈ ball y (v y) from ball_mem_nhds y hw')).mono
    rintro z ⟨⟨⟨hl,hd⟩,he⟩,hz⟩
    refine ⟨hl,hd,?_⟩
    have hzy : ‖z-y‖ < v y := by rwa [← dist_eq_norm]
    have hlip : (K+1)*v y+2*‖z-y‖ ≤ (K+3)*v x := by
      linarith only [hzy,hyx,mul_le_mul_of_nonneg_left hyx hk]
    rw [abs_sub_comm] at he
    refine (abs_sub_abs_le_abs_sub _ _).trans
      (he.trans ((mul_le_mul hlip hd (norm_nonneg _) (mul_nonneg (by positivity) (hv x))).trans_eq ?_))
    exact (mul_assoc _ _ _).symm
  refine hex.trans_eq ?_
  rw [Real.rpow_add_of_nonneg (hv x) zero_le_one d.pos.le,Real.rpow_one]
  unfold W
  ring

end UniqueCFT.Rigidity
end
