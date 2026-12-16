module

public import UniqueCFT.Selection.FiniteArm.Interval
import Mathlib.Tactic.Ring

/-!
# Curved cap costs at successive quadrupled radii

The period doubles with each quadrupling of the radius. The relative
cost is therefore halved, before the change in logarithmic weight.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter MeasureTheory Real Loop
open scoped Topology

variable {α B : ℝ} {G : ℝ → ℝ}

/-- The cap charge in a fixed rest frame. -/
def radiusTerm (G : ℝ → ℝ) (j : ℕ) (s : ℝ) :=
  (1/2 : ℝ)^j * shifted G (4^j) s

def radiusSeries (G : ℝ → ℝ) (s : ℝ) := ∑' j, radiusTerm G j s

theorem radiusWeight (α : ℝ) (j : ℕ) :
    (1/2 : ℝ)^j * shiftCost α (4^j) = tailRatio (2*α) ^ j := by
  rw [shiftCost_large α (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ),
    Real.rpow_mul_natCast (by norm_num), ← mul_pow, tailRatio,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  ring

theorem Budget.radius_term (h : Budget α B G) (j : ℕ) :
    Budget α (tailRatio (2*α) ^ j * B) (radiusTerm G j) := by
  have hi := h.shift (4^j)
  rw [← radiusWeight, mul_assoc]
  exact (hi.mean.scale (by positivity)).budget h.positive
    (measurable_const.mul hi.measurable) (fun _ => mul_nonneg (by positivity) (hi.nonneg _))

/-- On a single trajectory of finite cost, almost every starting
logarithmic radius supports the full geometric series. -/
theorem Budget.radius_series (h : Budget α B G) (ha : α < 1/2) :
    (∀ᵐ s : ℝ, Summable fun j => radiusTerm G j s) ∧
    Budget α ((1 - tailRatio (2*α))⁻¹ * B) (radiusSeries G) :=
  Budget.series h.radius_term
    ((hasSum_geometric_of_lt_one (tailRatio_pos _).le (tailRatio_lt (by linarith))).mul_right B)

theorem Budget.radius_tail (h : Budget α B G) (ha : α < 1/2) :
    ∀ᵐ s : ℝ, Tendsto (fun n => ∑' j, radiusTerm G (j + n) s) atTop (𝓝 0) := by
  filter_upwards [(h.radius_series ha).1] with s hs
  exact tendsto_sum_nat_add (f := fun j => radiusTerm G j s)

end UniqueCFT.Selection.FiniteArm
end
