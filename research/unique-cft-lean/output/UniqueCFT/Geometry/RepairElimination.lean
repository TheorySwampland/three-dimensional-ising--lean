module

public import UniqueCFT.Geometry.Repair

/-! Two angular scales remove the common normal pressure at each mesh
before taking limits. The pressure itself need not be bounded or convergent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Filter
open scoped Topology

/-- Change of angle scale for the second copy of the repair. -/
theorem double_tendsto :
    Tendsto (fun a : ℝ => 2 * a) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul 2
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact mul_pos two_pos ha

theorem doubled_slope :
    Tendsto (fun a => coefficient (2 * a) / a) (𝓝[>] 0) (𝓝 (-8)) := by
  have h := (coefficient_slope.comp double_tendsto).const_mul (2 : ℝ)
  rw [show (2 : ℝ) * -4 = -8 by norm_num] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  dsimp only [Function.comp_def]
  field_simp

theorem eventually_distinct :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), coefficient (2 * a) ≠ coefficient a := by
  filter_upwards [(doubled_slope.sub coefficient_slope).eventually_ne
    (by norm_num : (-8 : ℝ) - -4 ≠ 0)] with a ha
  exact fun he => ha (sub_eq_zero.mpr (congrArg (· / a) he))

/-- Coefficient of the first pressure equation in the elimination. -/
def firstWeight (a : ℝ) : ℝ :=
  coefficient (2 * a) / (coefficient (2 * a) - coefficient a)

/-- Coefficient of the second pressure equation in the elimination. -/
def secondWeight (a : ℝ) : ℝ :=
  -coefficient a / (coefficient (2 * a) - coefficient a)

theorem firstWeight_limit : Tendsto firstWeight (𝓝[>] 0) (𝓝 2) := by
  have h := doubled_slope.div (doubled_slope.sub coefficient_slope) (by norm_num)
  rw [show (-8 : ℝ) / (-8 - -4) = 2 by norm_num] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  dsimp only [Pi.div_apply]
  rw [firstWeight, ← sub_div, div_div_div_cancel_right₀ ha.ne']

theorem secondWeight_limit : Tendsto secondWeight (𝓝[>] 0) (𝓝 (-1)) := by
  have h := coefficient_slope.neg.div (doubled_slope.sub coefficient_slope) (by norm_num)
  rw [show (- -4 : ℝ) / (-8 - -4) = -1 by norm_num] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  dsimp only [Pi.div_apply]
  rw [secondWeight, ← sub_div, ← neg_div, div_div_div_cancel_right₀ ha.ne']

/-- The two equations are solved exactly with weights tending to 2 and −1. -/
theorem eliminate_exact {a : ℝ} (ha : coefficient (2 * a) ≠ coefficient a) (D H : ℝ) :
    firstWeight a * (D + coefficient a * H) +
    secondWeight a * (D + coefficient (2 * a) * H) = D := by
  have h := sub_ne_zero.mpr ha
  unfold firstWeight secondWeight
  field_simp
  ring

/-- The constant part tends to zero as soon as both pressure equations
hold up to vanishing errors. H may include a radius weight or an average
over a common test because the coefficients depend only on the angle. -/
theorem eliminate_pressure {ι : Type*} {l : Filter ι} {a D H : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0))
    (h₁ : Tendsto (fun i => D i + coefficient (a i) * H i) l (𝓝 0))
    (h₂ : Tendsto (fun i => D i + coefficient (2 * a i) * H i) l (𝓝 0)) :
    Tendsto D l (𝓝 0) := by
  have h := ((firstWeight_limit.comp ha).mul h₁).add ((secondWeight_limit.comp ha).mul h₂)
  rw [mul_zero, mul_zero, zero_add] at h
  exact h.congr' ((ha.eventually eventually_distinct).mono fun i hi =>
    eliminate_exact hi (D i) (H i))

end UniqueCFT.Geometry.FourArc
end
