module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strict outward pairing at a boundary point makes the opposite
motion enter the ball. Interior points require only continuity of the
individual straight segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β M r : ℝ} {U : E → E} {v : E → ℝ} {ω : Form E}

theorem Directions.stays (h : Directions β M r v ω U) (x : E)
    (hx : x ∈ closedBall (0:E) r) (hv : 0 < v x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x-t • U x ∈ closedBall (0:E) r := by
  rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with he|hi
  · have hu := h x hx hv
    have hp := hu.2.1 he
    have hle : ‖U x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu.1
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hp).filter_mono (nhdsWithin_le_nhds (s := Ioi _))] with t ht ht'
    have ht₀ : 0 < t := ht
    have hh : t < ⟪x,U x⟫ := ht'
    rw [mem_closedBall_zero_iff,← he]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,norm_smul_of_nonneg ht₀.le,mul_pow,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg t),
      mul_lt_mul_of_pos_left hh ht₀,sq_nonneg t]
  have hc : Continuous (fun t : ℝ => x-t • U x) :=
    continuous_const.sub (continuous_id'.smul continuous_const)
  have hn : x - (0:ℝ) • U x ∈ ball (0:E) r := by
    simpa only [zero_smul,sub_zero,mem_ball_zero_iff] using hi
  exact (((hc.tendsto 0).eventually (isOpen_ball.eventually_mem hn)).mono
    (fun _ h' => ball_subset_closedBall h')).filter_mono nhdsWithin_le_nhds

end UniqueCFT.Rigidity.Chain.Tariff
end
