module

public import UniqueCFT.Entropy.Loop.Column.Proximity
public import UniqueCFT.Entropy.Half.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize each annulus by its inner radius. One finite mesh
depending only on K then covers every level around every tip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Column.Proximity

open Real Metric Half

def Net (K : ℝ) (F : Finset ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 10*K → ∃ w ∈ F, ‖z - w‖ ≤ 1

theorem exists_net (K : ℝ) : ∃ F : Finset ℂ, Net K F := by
  obtain ⟨X,_,hf,hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : ℂ) (10*K)) zero_lt_one
  refine ⟨hf.toFinset,fun z hz => ?_⟩
  obtain ⟨w,hw,hd⟩ := Set.mem_iUnion₂.mp (hc (mem_closedBall.mpr (by rwa [dist_zero_right])))
  exact ⟨w,hf.mem_toFinset.mpr hw, by rw [← dist_eq_norm]; exact (mem_ball.mp hd).le⟩

variable {K R δ x r : ℝ} {F : Finset ℂ} {z t : ℂ}

theorem Net.approximate (h : Net K F) (hr : 0 < r) (hz : ‖z-t‖ ≤ 10*K*r) :
    ∃ w ∈ F, ‖z - (t + (r : ℂ) * w)‖ ≤ r := by
  have hd : ‖(z-t)/(r:ℂ)‖ ≤ 10*K := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr hz
  obtain ⟨w,hw,hu⟩ := h _ hd
  have he : z - (t + (r : ℂ) * w) = (r : ℂ) * ((z - t) / (r : ℂ) - w) := by
    rw [mul_sub,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring
  refine ⟨w,hw,?_⟩
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hu

def radius (K δ : ℝ) (j : ℕ) := δ/(5*K)*2^j

theorem first_le (hk : 0 < K) (hd : 0 < δ) (j : ℕ) :
    δ/(5*K) ≤ radius K δ j :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem dyadic (hk : 0 < K) (hd : 0 < δ) (hx : δ ≤ x) (hu : x ≤ R) :
    ∃ j < levels (R/δ), 5*K*radius K δ j ≤ x ∧ x ≤ 10*K*radius K δ j := by
  have hr := div_pos (hd.trans_le (hx.trans hu)) hd
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hd).mpr hx) (by norm_num : (1:ℝ) < 2)
  have hp : 2 + R/δ ≤ (2:ℝ)^levels (R/δ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)
  have hlt : j < levels (R/δ) := by
    by_contra! hh
    have hg := hp.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh)
    linarith only [hg,hj,div_le_div_of_nonneg_right hu hd.le]
  have he : 5*K*radius K δ j = δ*2^j := by
    rw [radius,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [pow_succ] at hj'
  exact ⟨j,hlt,by linarith only [he,(le_div_iff₀ hd).mp hj],
    by linarith only [he,(div_lt_iff₀ hd).mp hj']⟩

end UniqueCFT.Entropy.Sweep.Column.Proximity
end
