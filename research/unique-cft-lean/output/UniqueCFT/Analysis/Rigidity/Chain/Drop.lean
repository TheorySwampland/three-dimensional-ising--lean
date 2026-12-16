module

public import UniqueCFT.Analysis.Rigidity.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Arbitrarily small descending steps give a point at any prescribed
lower level. Minimize the height on the compact set of affordable
endpoints that have not crossed the prescribed level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {W : E → ℝ} {r B : ℝ} {x : E}

structure Drop (W : E → ℝ) (r B : ℝ) : Prop where
  positive : 0 < B
  continuous : ContinuousOn W (closedBall (0:E) r)
  nonneg : ∀ y ∈ closedBall (0:E) r, 0 ≤ W y
  next : ∀ y ∈ ball (0:E) r, 0 < W y →
    ∃ᶠ z in 𝓝 y, W z < W y ∧ ‖z-y‖ ≤ B*(W y-W z)

namespace Drop

variable [ProperSpace E] (h : Drop W r B)

include h

theorem reach (hx : x ∈ closedBall (0:E) r) (hr : ‖x‖+B*W x < r)
    {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ W x) :
    ∃ y ∈ closedBall (0:E) r, W y = t ∧ ‖y-x‖ ≤ B*(W x-t) ∧ ‖y‖+B*W y < r := by
  let T := { y ∈ closedBall (0:E) r | ‖y-x‖ ≤ B*(W x-W y) }
  let S := {y ∈ T | t ≤ W y}
  have hT : T ⊆ closedBall (0:E) r := fun _ hy => hy.1
  have hS : S ⊆ closedBall (0:E) r := fun _ hy => hy.1.1
  have hc : IsClosed T := isClosed_closedBall.isClosed_le
    (continuousOn_id.sub continuousOn_const).norm
    (continuousOn_const.mul (continuousOn_const.sub h.continuous))
  have hs : IsClosed S := hc.isClosed_le continuousOn_const (h.continuous.mono hT)
  obtain ⟨y,⟨⟨hy,hd⟩,hu⟩,hm⟩ :=
    ((isCompact_closedBall (0:E) r).of_isClosed_subset hs hS).exists_isMinOn
      ⟨x,⟨hx,by simp⟩,hl⟩ (h.continuous.mono hS)
  have hr' : ‖y‖+B*W y < r := by
    linarith only [hr,hd,norm_sub_norm_le y x]
  have he : W y = t := by
    by_contra hne
    have ht' := hu.lt_of_ne (Ne.symm hne)
    have hp := ht.trans_lt ht'
    have hy' : y ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right]
      exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_pos h.positive hp).le) hr'
    have he' : ∀ᶠ z in 𝓝 y, t < W z :=
      (h.continuous.continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hy') ball_subset_closedBall)).eventually
        (lt_mem_nhds ht')
    obtain ⟨z,⟨hz,hd'⟩,hb,hz'⟩ := ((h.next y hy' hp).and_eventually
      ((isOpen_ball.eventually_mem hy').and he')).exists
    have hzs : z ∈ S := by
      refine ⟨⟨ball_subset_closedBall hb,?_⟩,hz'.le⟩
      linarith only [hd,hd',norm_sub_le_norm_sub_add_norm_sub z y x]
    exact hz.not_ge (hm hzs)
  exact ⟨y,hy,he,by rwa [← he],hr'⟩

end Drop
end UniqueCFT.Rigidity.Chain
end
