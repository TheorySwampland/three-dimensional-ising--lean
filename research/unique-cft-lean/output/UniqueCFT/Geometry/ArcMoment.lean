module

public import UniqueCFT.Geometry.RepairHeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact torque of a constant pressure on an oriented circle arc.
The angular variable absorbs the signed radius from the length element.
The primitive is the position projected on the moving normal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory Filter
open scoped Topology

theorem dot_normal_deriv (p : Plane) (θ : ℝ) :
    HasDerivAt (fun t => dot p (normal t)) (arm p (normal θ)) θ :=
  ((hasDerivAt_sin θ).const_mul p.1).add ((hasDerivAt_cos θ).const_mul p.2)

theorem arc_projection_deriv (p u : Plane) (s θ : ℝ) :
    HasDerivAt (fun t => dot (circleArc p u s t) (normal t))
      (arm (circleArc p u s θ) (normal θ)) θ := by
  have he (t : ℝ) : dot (circleArc p u s t) (normal t) =
      dot p (normal t) + s * (1 - dot u (normal t)) := by
    rw [circleArc, arcEnd, dot_add, dot_smul, dot_sub,
      show dot (normal t) (normal t) = 1 from square_normal _]
  simp_rw [he]
  have hd := (dot_normal_deriv p θ).add (((dot_normal_deriv u θ).const_sub 1).const_mul s)
  apply hd.congr_deriv
  rw [circleArc, arcEnd, arm_add, arm_smul, arm_sub, arm_self, zero_sub]

/-- Oriented integral of constant pressure against the tangential arm. -/
def bulkTorque (p u v : Plane) (s Λ : ℝ) : ℝ :=
  ∫ θ in angle u..angle v, Λ * arm (circleArc p u s θ) (normal θ)

theorem bulkTorque_eq (p : Plane) {u v : Plane} (s Λ : ℝ)
    (hu : normal (angle u) = u) (hv : normal (angle v) = v) :
    bulkTorque p u v s Λ = Λ * (dot (arcEnd p u v s) v - dot p u) := by
  have hc : Continuous (fun θ => arm (circleArc p u s θ) (normal θ)) := by
    unfold arm dot tangent circleArc arcEnd normal
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => arc_projection_deriv p u s θ) (hc.intervalIntegrable (angle u) (angle v))
  rw [bulkTorque, intervalIntegral.integral_const_mul, h]
  simp only [circleArc, arcEnd, hu, hv, sub_self, smul_zero, add_zero]

namespace FourArc

/-- Total constant-pressure torque of the four short arcs. The retained
base circle has zero arm pointwise. -/
def chainBulk (R r a Y Z : ℝ) : ℝ :=
  bulkTorque (p₀ R r a) (n₀ a) (n₁ a) r Y +
  bulkTorque (p₁ R r a) (n₁ a) (n₂ a) (-R) Z +
  bulkTorque (p₂ R r a) (n₂ a) (n₃ a) r Y +
  bulkTorque (p₃ R r a) (n₃ a) (n₄ a) (-R) Z

/-- The constant bulk terms telescope to the five normal projection
jumps used in the contact formula. The original disk pressure X cancels. -/
theorem eventually_chainBulk :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R r X Y Z : ℝ,
      chainBulk R r a Y Z =
        dot (p₀ R r a) (n₀ a) * (X - Y) +
        dot (p₁ R r a) (n₁ a) * (Y - Z) +
        dot (p₂ R r a) (n₂ a) * (Z - Y) +
        dot (p₃ R r a) (n₃ a) * (Y - Z) +
        dot (p₄ R r a) (n₄ a) * (Z - X) := by
  filter_upwards [slope₀.chart, slope₁.chart, slope₂.chart, slope₃.chart, slope₄.chart]
    with a h₀ h₁ h₂ h₃ h₄ R r X Y Z
  rw [chainBulk, bulkTorque_eq _ _ _ h₀ h₁, bulkTorque_eq _ _ _ h₁ h₂,
    bulkTorque_eq _ _ _ h₂ h₃, bulkTorque_eq _ _ _ h₃ h₄]
  change Y * (dot (p₁ R r a) (n₁ a) - dot (p₀ R r a) (n₀ a)) +
    Z * (dot (p₂ R r a) (n₂ a) - dot (p₁ R r a) (n₁ a)) +
    Y * (dot (p₃ R r a) (n₃ a) - dot (p₂ R r a) (n₂ a)) +
    Z * (dot (p₄ R r a) (n₄ a) - dot (p₃ R r a) (n₃ a)) = _
  rw [initial_height, terminal_height]
  ring

end FourArc
end UniqueCFT.Geometry
end
