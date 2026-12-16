module

public import UniqueCFT.Geometry.Pulse.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact causal regions between a point and a global spacelike
slice. A sign of absolute value one treats past and future together. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

/-- Translation in ordinary time, in null coordinates. -/
def timeVector (t : ℝ) : Point := (-t, 0, t)

def atTime (t : ℝ) (z : ℂ) : Point := plane z + timeVector t

@[fun_prop] theorem continuous_atTime : Continuous (fun p : ℝ × ℂ => atTime p.1 p.2) := by
  unfold atTime timeVector
  fun_prop

@[fun_prop] theorem continuous_atTime_left (t : ℝ) : Continuous (atTime t) := by
  unfold atTime
  fun_prop

@[simp] theorem position_atTime (t : ℝ) (z : ℂ) : position (atTime t z) = z := by
  apply Complex.ext <;> simp [atTime, plane, timeVector, position]
  ring

@[simp] theorem time_atTime (t : ℝ) (z : ℂ) : time (atTime t z) = t := by
  simp [atTime, plane, timeVector, time]

@[simp] theorem atTime_position (p : Point) : atTime (time p) (position p) = p := by
  ext <;> simp [atTime, plane, timeVector, time, position] <;> ring

theorem time_sub_vector (p : Point) (t : ℝ) :
    time (p - timeVector t) = time p - t := by
  simp [time, timeVector]
  ring

theorem position_sub_vector (p : Point) (t : ℝ) :
    position (p - timeVector t) = position p := by
  apply Complex.ext <;> simp [timeVector, position]

namespace Slice

variable (f : Slice) {σ : ℝ} {p q : Point}

/-- The portion of one closed cone above or below the graph. -/
def slab (σ : ℝ) (p : Point) : Set Point :=
  {q | dist (position p) (position q) ≤ σ * time p - σ * time q ∧
    σ * f.height (position q) ≤ σ * time q}

theorem slab_closed (σ : ℝ) (p : Point) : IsClosed (f.slab σ p) := by
  have hc : Continuous f.height := f.lip.continuous
  exact (isClosed_le (continuous_const.dist continuous_position)
    (continuous_const.sub (continuous_const.mul continuous_time))).inter
      (isClosed_le (continuous_const.mul (hc.comp continuous_position))
        (continuous_const.mul continuous_time))

theorem signed_lip (hσ : |σ| = 1) (x y : ℂ) :
    σ * f.height x - σ * f.height y ≤ f.speed * dist x y := by
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, hσ, one_mul, ← Real.dist_eq]
  exact f.lip.dist_le_mul x y

theorem slab_time (hσ : |σ| = 1) (hq : q ∈ f.slab σ p) :
    |time p - time q| = σ * time p - σ * time q := by
  rw [← abs_of_nonneg (dist_nonneg.trans hq.1), ← mul_sub, abs_mul, hσ, one_mul]

theorem slab_causal (hσ : |σ| = 1) (hq : q ∈ f.slab σ p) : ¬spacelike p q := by
  rw [spacelike_dist, not_lt, f.slab_time hσ hq]
  exact hq.1

/-- The cone radius depends only on the time gap at p and the strict
Lipschitz margin of the graph. -/
theorem slab_bound (hσ : |σ| = 1) (hq : q ∈ f.slab σ p) :
    |time p - time q| ≤ |time p - f.height (position p)| / (1 - f.speed) := by
  have hspeed : (f.speed : ℝ) < 1 := f.strict
  have h₁ := f.signed_lip hσ (position p) (position q)
  have h₂ := mul_le_mul_of_nonneg_left hq.1 f.speed.coe_nonneg
  have h₃ := le_abs_self (σ * (time p - f.height (position p)))
  rw [abs_mul, hσ, one_mul, mul_sub] at h₃
  rw [le_div_iff₀ (sub_pos.mpr hspeed), f.slab_time hσ hq]
  linarith only [h₁, h₂, h₃, hq.2]

theorem slab_compact (hσ : |σ| = 1) (p : Point) : IsCompact (f.slab σ p) := by
  let R := |time p - f.height (position p)| / (1 - f.speed)
  have hk := ((isCompact_closedBall (time p) R).prod
    (isCompact_closedBall (position p) R)).image continuous_atTime
  refine hk.of_isClosed_subset (f.slab_closed _ _) ?_
  intro q hq
  have ht := f.slab_bound hσ hq
  refine ⟨(time q, position q), ⟨?_, ?_⟩, atTime_position q⟩
  · exact mem_closedBall.mpr ((dist_comm _ _).trans_le ((Real.dist_eq _ _).trans_le ht))
  · exact mem_closedBall.mpr ((dist_comm _ _).trans_le
      ((hq.1.trans_eq (f.slab_time hσ hq).symm).trans ht))

end Slice
end UniqueCFT.Geometry.Pulse
end
