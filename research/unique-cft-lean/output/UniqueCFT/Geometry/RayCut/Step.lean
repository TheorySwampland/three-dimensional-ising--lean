module

public import UniqueCFT.Geometry.RayCut.Lower
public import UniqueCFT.Geometry.RayCut.Upper
public import UniqueCFT.Geometry.Pulse.StepSlope
public import UniqueCFT.Geometry.Pulse.RailFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving frames at all points of an infinite positive pulse run.
The uniform error in the longitudinal coordinate alone controls both
parabolic envelopes. The bend disappears by completing the square. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Geometry.Pulse Wedge Set Filter
open scoped Topology

variable {R h τ k d : ℝ}

theorem place_eq_railFrame (R : ℝ) : place R = railFrame R := rfl

/-- Full real range of the two horizontal tip coordinates. -/
theorem tip_surjective (hh : 0 < h) (ht : 0 < τ) (ht' : τ < 1 / 4)
    (s : ℝ) (hk : |s| * |k| < 1) :
    Function.Surjective (fun u => u + s * bend h τ k u) := by
  intro y
  let r := |y| / (1 - |s| * |k|)
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) (sub_pos.mpr hk).le
  have he : (1 - |s| * |k|) * r = |y| := mul_div_cancel₀ _ (sub_pos.mpr hk).ne'
  have hb (x : ℝ) : |s * bend h τ k x| ≤ |s| * (|k| * |x|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_bend_le _ _ hh ht ht') (abs_nonneg _)
  have hp := abs_le.mp (hb r)
  have hm := abs_le.mp (hb (-r))
  rw [abs_neg, abs_of_nonneg hr] at hm
  rw [abs_of_nonneg hr] at hp
  have hc : Continuous (fun u => u + s * bend h τ k u) :=
    continuous_id.add (continuous_const.mul (continuous_bend _ _ ht ht'))
  have hy : y ∈ Icc (-r + s * bend h τ k (-r)) (r + s * bend h τ k r) := by
    constructor <;> linarith only [he, hp.1, hm.2, neg_le_abs y, le_abs_self y]
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (neg_le_self hr) hc.continuousOn hy
  exact ⟨u, hu⟩

theorem upper_parabola (hR : 0 < R) (hd : 0 < d) (x b : ℝ) :
    (x + R * b) ^ 2 / (2 * R + d) ≤ x ^ 2 / (R + d) + R * b ^ 2 := by
  have he := transverse_bound hR (by linarith : R < 2 * R + d) 0 (-R * b) x
  rw [show 2 * R + d - R = R + d by ring, zero_sub, neg_sq,
    neg_mul, sub_neg_eq_add, sub_neg_eq_add, zero_add,
    show (R * b) ^ 2 / R = R * b ^ 2 by field_simp] at he
  exact he

theorem lower_parabola (hR : 0 < R) (hd : 0 < d) (x b : ℝ) :
    x ^ 2 / (R + d) ≤ (x - R * b) ^ 2 / d + R * b ^ 2 := by
  have he := transverse_bound hR (by linarith : R < R + d) (R * b) 0 x
  rw [add_sub_cancel_left, sub_zero, sub_zero, sub_sq_comm,
    show (R * b) ^ 2 / R = R * b ^ 2 by field_simp] at he
  exact he

theorem step_envelopes (hR : 0 < R) (hd : 0 < d) (hh : 0 < h)
    (ht : 0 < τ) (ht' : τ < 1 / 4) (hk : mean τ k = (R + d)⁻¹) (x : ℝ) :
    (x + R * bend h τ k x) ^ 2 / (2 * R + d) - |k| * h ^ 2 ≤
        drift h τ k x + R * bend h τ k x ^ 2 ∧
      2 * R + drift h τ k x - R * bend h τ k x ^ 2 ≤
        2 * R + (x - R * bend h τ k x) ^ 2 / d + |k| * h ^ 2 := by
  have he := abs_le.mp (drift_error k x hh ht.le (by linarith))
  rw [hk, ← div_eq_inv_mul] at he
  exact ⟨by linarith only [he.1, upper_parabola hR hd x (bend h τ k x)],
    by linarith only [he.2, lower_parabola hR hd x (bend h τ k x)]⟩

end UniqueCFT.Geometry.RayCut
end
