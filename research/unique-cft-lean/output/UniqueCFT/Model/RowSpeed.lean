module

public import UniqueCFT.Geometry.Pulse.Short.Gauge
public import UniqueCFT.Entropy.Pulse.Position
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common countable schedule for the contact and the marked tiles.
Speeds have dyadic margins. At each speed the step sequence is fixed
independently of the radius, allowing one null set for flat tubes of
all relevant lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.SharedRows

open Geometry.Pulse Geometry.Pulse.Short Filter
open scoped Topology

def shoulder (n : ℕ) : ℝ := fraction n / 4

def velocity (R : ℝ) (n : ℕ) : ℝ := (1 - fraction n) / R

def step (j : ℕ) : ℝ := 1 / (2 : ℝ)^j

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

theorem step_small : Tendsto step atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall step_pos⟩
  change Tendsto (fun n => step n) atTop (𝓝 0)
  simpa only [step, one_div, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

theorem fraction_small : Tendsto fraction atTop (𝓝 0) := by
  change Tendsto (fun n => step n ^ 2) atTop (𝓝 0)
  simpa only [zero_pow (by decide : 2 ≠ 0)] using (tendsto_nhdsWithin_iff.mp step_small).1.pow 2

theorem mean_limit (R : ℝ) :
    Tendsto (fun n => mean (shoulder n) (velocity R n)) atTop (𝓝 R⁻¹) := by
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((fraction_small.div_const 4).const_mul 2)
  have h₂ := ((tendsto_const_nhds (x := (1 : ℝ))).sub fraction_small).div_const R
  simpa only [mean, shoulder, velocity, zero_div, mul_zero, sub_zero, one_mul, one_div] using h₁.mul h₂

variable {R : ℝ} {n : ℕ}

theorem shoulder_pos (n : ℕ) : 0 < shoulder n := div_pos (fraction_pos n) (by norm_num)

theorem fraction_lt (hn : 0 < n) : fraction n < 1 := by
  have hh : 1 < (2 : ℝ)^n := one_lt_pow₀ (by norm_num) hn.ne'
  exact pow_lt_one₀ (by positivity) ((one_div_lt_one_div_of_lt zero_lt_one hh).trans_eq
    one_div_one) (by decide)

theorem shoulder_lt (hn : 0 < n) : shoulder n < 1/4 :=
  div_lt_div_of_pos_right (fraction_lt hn) (by norm_num)

theorem velocity_pos (hR : 0 < R) (hn : 0 < n) : 0 < velocity R n :=
  div_pos (sub_pos.mpr (fraction_lt hn)) hR

theorem margin (hR : 0 < R) (hn : 0 < n) :
    fraction n = 1 - R * |velocity R n| := by
  rw [abs_of_pos (velocity_pos hR hn), velocity, mul_div_cancel₀ _ hR.ne', sub_sub_cancel]

theorem subluminal (hR : 0 < R) (hn : 0 < n) : R * |velocity R n| < 1 :=
  sub_pos.mp ((margin hR hn) ▸ fraction_pos n)

theorem mean_margin (hR : 0 < R) (n : ℕ) :
    1 - R * mean (shoulder n) (velocity R n) ≤ 2 * fraction n := by
  rw [mean, velocity, mul_left_comm R, mul_div_cancel₀ _ hR.ne', shoulder]
  linarith only [fraction_pos n, sq_nonneg (fraction n)]

theorem speed (hR : 0 < R) (hn : 0 < n) (j : ℕ) :
    Speed R (step j) (shoulder n) (velocity R n) :=
  ⟨hR, step_pos j, shoulder_pos n, shoulder_lt hn, subluminal hR hn⟩

end UniqueCFT.Entropy.Pulse.SharedRows
end
