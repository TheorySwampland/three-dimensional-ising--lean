module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Passing from arbitrarily short descending steps to a zero of the
residual. A minimum on a compact set of affordable endpoints replaces
an infinite chain of steps or a differential equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {H W : E → ℝ} {r B K : ℝ} {x : E}

theorem descend (hB : 0 < B)
    (hw : ContinuousOn W (closedBall (0:E) r))
    (hh : ContinuousOn H (closedBall (0:E) r))
    (hn : ∀ y ∈ closedBall (0:E) r, 0 ≤ W y)
    (hz : ∀ y ∈ closedBall (0:E) r, W y = 0 → H y = 0)
    (hx : x ∈ closedBall (0:E) r) (hr : ‖x‖ + B*W x < r)
    (step : ∀ y ∈ ball (0:E) r, W y ≤ W x → 0 < W y →
      ∃ᶠ z in 𝓝 y, W z < W y ∧ ‖z-y‖ ≤ B*(W y-W z) ∧
        |H y|-|H z| ≤ K*(W y-W z)) :
    |H x| ≤ K*W x := by
  let T := { y ∈ closedBall (0:E) r | ‖y-x‖ ≤ B*(W x-W y) }
  let U := { y ∈ T | |H x|-|H y| ≤ K*(W x-W y) }
  have hT : T ⊆ closedBall (0:E) r := fun _ h => h.1
  have hU : U ⊆ closedBall (0:E) r := fun _ h => h.1.1
  have hc : IsClosed T := isClosed_closedBall.isClosed_le
    (continuousOn_id.sub continuousOn_const).norm
    (continuousOn_const.mul (continuousOn_const.sub hw))
  have hu : IsClosed U := hc.isClosed_le (continuousOn_const.sub (hh.mono hT).abs)
    (continuousOn_const.mul (continuousOn_const.sub (hw.mono hT)))
  have hxu : x ∈ U := ⟨⟨hx,by simp⟩,by simp⟩
  obtain ⟨y,⟨⟨hy,hd⟩,he⟩,hmin⟩ := ((isCompact_closedBall (0:E) r).of_isClosed_subset hu hU
    ).exists_isMinOn ⟨x,hxu⟩ (hw.mono hU)
  have hle : W y ≤ W x := hmin hxu
  have h₀ := hn y hy
  rcases h₀.eq_or_lt with h₀ | h₀
  · rw [hz y hy h₀.symm,h₀.symm,abs_zero,sub_zero,sub_zero] at he
    exact he
  have hy' : y ∈ ball (0:E) r := by
    rw [mem_ball,dist_zero_right]
    linarith only [hr,hd,mul_nonneg hB.le h₀.le,norm_sub_norm_le y x]
  obtain ⟨z,⟨hl,hd',he'⟩,hz'⟩ := ((step y hy' hle h₀).and_eventually
    (show ∀ᶠ z in 𝓝 y, z ∈ ball (0:E) r from isOpen_ball.mem_nhds hy')).exists
  have hzu : z ∈ U := by
    refine ⟨⟨ball_subset_closedBall hz',?_⟩,?_⟩
    · linarith only [hd,hd',norm_sub_le_norm_sub_add_norm_sub z y x]
    · linarith only [he,he']
  exact (hl.not_ge (hmin hzu)).elim

end UniqueCFT.Rigidity
end
