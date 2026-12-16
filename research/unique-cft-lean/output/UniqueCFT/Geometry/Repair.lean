module

public import UniqueCFT.Geometry.ArcClosure

/-! Lever arms of the four signed arcs. Only a single scalar coefficient
depending on the angle multiplies the uncompensated normal pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Real
open scoped Topology

@[simp] theorem arm_self (u : Plane) : arm u u = 0 := by
  simp only [arm, dot, tangent]
  ring

theorem arm_smul (s : ℝ) (p u : Plane) : arm (s • p) u = s * arm p u := by
  simp [arm, dot, tangent]
  ring

theorem arm_add (p q u : Plane) : arm (p + q) u = arm p u + arm q u := by
  simp [arm, dot, tangent]
  ring

theorem arm_sub (p q u : Plane) : arm (p - q) u = arm p u - arm q u := by
  simp [arm, dot, tangent]
  ring

/-- Exact rotational arm at signed angular distance φ from a junction. -/
theorem arm_circleArc (p : Plane) (s θ φ : ℝ) :
    arm (circleArc p (normal θ) s (θ + φ)) (normal (θ + φ)) =
      arm p (normal θ) * cos φ - (dot p (normal θ) - s) * sin φ := by
  rw [circleArc, arcEnd, arm_add, arm_smul, arm_sub, arm_self, arm_normal,
    show θ - (θ + φ) = -φ by ring, sin_neg]
  simp only [arm, dot, tangent, normal, cos_add, sin_add]
  ring

theorem arm_circleArc_before (p : Plane) (s θ φ : ℝ) :
    arm (circleArc p (normal θ) s (θ - φ)) (normal (θ - φ)) =
      arm p (normal θ) * cos φ + (dot p (normal θ) - s) * sin φ := by
  simpa [sub_eq_add_neg] using arm_circleArc p s θ (-φ)

namespace FourArc

/-- First tangential arm in units of R + r. -/
def lever₁ (a : ℝ) : ℝ := arm (n₀ a) (n₁ a)

/-- Second tangential arm in units of R + r. -/
def lever₂ (a : ℝ) : ℝ := arm (n₀ a) (n₂ a) + arm (n₁ a) (n₂ a)

/-- Third tangential arm in units of R + r. -/
def lever₃ (a : ℝ) : ℝ := 2 * arm (n₄ a) (n₃ a)

/-- Common pressure coefficient after the radius factor is absorbed in the reading. -/
def coefficient (a : ℝ) : ℝ := lever₁ a + lever₂ a + lever₃ a

theorem initial_arm (R r a : ℝ) : arm (p₀ R r a) (n₀ a) = 0 := by
  rw [p₀, arm_smul, arm_self, mul_zero]

theorem terminal_arm (R r a : ℝ) : arm (p₄ R r a) (n₄ a) = 0 := by
  rw [closure, arm_smul, arm_self, mul_zero]

theorem first_arm (R r a : ℝ) : arm (p₁ R r a) (n₁ a) = (R + r) * lever₁ a := by
  rw [first_joint, arm_add, arm_smul, arm_smul, arm_self, mul_zero, add_zero, lever₁]

theorem second_arm (R r a : ℝ) : arm (p₂ R r a) (n₂ a) = (R + r) * lever₂ a := by
  rw [second_joint, arm_sub, arm_smul, arm_smul, arm_self, mul_zero, sub_zero,
    arm_add, lever₂]

theorem third_arm (R r a : ℝ) : arm (p₃ R r a) (n₃ a) = (R + r) * lever₃ a := by
  rw [third_joint, arm_sub, arm_smul, arm_smul, arm_self, mul_zero, sub_zero, lever₃]
  ring

theorem sum_arm (R r a : ℝ) :
    arm (p₁ R r a) (n₁ a) + arm (p₂ R r a) (n₂ a) + arm (p₃ R r a) (n₃ a) =
      (R + r) * coefficient a := by
  rw [first_arm, second_arm, third_arm, coefficient, mul_add, mul_add]

theorem lever₁_slope : Tendsto (fun a => lever₁ a / a) (𝓝[>] 0) (𝓝 (-8)) := by
  simpa [lever₁] using slope₀.arm_ratio slope₁

theorem lever₂_slope : Tendsto (fun a => lever₂ a / a) (𝓝[>] 0) (𝓝 10) := by
  have h := (slope₀.arm_ratio slope₂).add (slope₁.arm_ratio slope₂)
  norm_num [lever₂, add_div] at h ⊢
  exact h

theorem lever₃_slope : Tendsto (fun a => lever₃ a / a) (𝓝[>] 0) (𝓝 (-6)) := by
  have h := (slope₄.arm_ratio slope₃).const_mul 2
  norm_num [lever₃, mul_div_assoc] at h ⊢
  exact h

/-- Nonzero first-order coefficient of the four-arc pressure balance. -/
theorem coefficient_slope : Tendsto (fun a => coefficient a / a) (𝓝[>] 0) (𝓝 (-4)) := by
  have h := (lever₁_slope.add lever₂_slope).add lever₃_slope
  norm_num [coefficient, add_div] at h ⊢
  exact h

end FourArc
end UniqueCFT.Geometry
end
