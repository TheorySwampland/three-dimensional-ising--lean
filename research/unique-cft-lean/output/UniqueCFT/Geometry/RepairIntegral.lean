module

public import UniqueCFT.Geometry.RepairPressure
public import UniqueCFT.Geometry.ArcSimple

/-! Rotation balance for the actual four-arc repair.
The exact reduction to the measured torque applies on a simple graph
and has an angular threshold independent of radii and pressure profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open FourArc Filter
open scoped Topology

/-- Ten pressure profiles on the five junctions of the replacement. -/
structure RepairPressure where
  start : JointPressure
  first : JointPressure
  second : JointPressure
  third : JointPressure
  finish : JointPressure

namespace RepairPressure

/-- Angular measurements in the signed traversal order. -/
def read (u : RepairPressure) (R r : ℝ) : RepairMeasurement :=
  ⟨u.start.read (R + 2 * r) r, u.first.read r (-R), u.second.read (-R) r,
    u.third.read r (-R), u.finish.read (-R) (R + 2 * r)⟩

/-- Total rotational pressure moment of the four compared arcs and
the measured neighborhoods of the five contacts. -/
def integral (u : RepairPressure) (R r a Y Z : ℝ) : ℝ :=
  chainBulk R r a Y Z +
  u.start.moment (p₀ R r a) (angle (n₀ a)) (R + 2 * r) r +
  u.first.moment (p₁ R r a) (angle (n₁ a)) r (-R) +
  u.second.moment (p₂ R r a) (angle (n₂ a)) (-R) r +
  u.third.moment (p₃ R r a) (angle (n₃ a)) r (-R) +
  u.finish.moment (p₄ R r a) (angle (n₄ a)) (-R) (R + 2 * r)

/-- Convert the integral into exact five-contact readings. Changing the
bulk pressure X of the unmodified circle leaves this identity unchanged. -/
theorem eventually_integral_eq :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (u : RepairPressure) (R r X Y Z : ℝ),
      0 < R → 0 < r → u.integral R r a Y Z = (u.read R r).torque R r a X Y Z := by
  filter_upwards [eventually_chainBulk, slope₀.chart, slope₁.chart, slope₂.chart, slope₃.chart,
    slope₄.chart] with a h h₀ h₁ h₂ h₃ h₄ u R r X Y Z hR hr
  have hx := (show 0 < R + 2 * r by linarith).ne'
  have hn := neg_ne_zero.mpr hR.ne'
  simp only [integral, RepairMeasurement.torque, read, h R r X Y Z,
    u.start.torque_eq _ h₀ hx hr.ne', u.first.torque_eq _ h₁ hr.ne' hn,
    u.second.torque_eq _ h₂ hn hr.ne', u.third.torque_eq _ h₃ hr.ne' hn,
    u.finish.torque_eq _ h₄ hn hx]
  ring

/-- An exact formula in terms of the normalized readings alone. -/
theorem eventually_reduced :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (u : RepairPressure) (R r Y Z : ℝ),
      0 < R → 0 < r →
      u.integral R r a Y Z = ((u.read R r).reduce R r Y Z).torque a ((R + r) * Y) := by
  filter_upwards [eventually_integral_eq, eventually_torque_eq] with a h h' u R r Y Z hR hr
  exact (h u R r 0 Y Z hR hr).trans (h' _ _ _ _ _ _)

/-- All geometric and algebraic conclusions hold on the same interval
of angles, before selecting either radius or any pressure profile. -/
theorem eventually_valid :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R r : ℝ, 0 < R → 0 < r →
      GraphSpan (chain R r a) (p₀ R r a) (p₄ R r a) ∧
      chain R r a ∩ retainedCircle (R + 2 * r) (p₀ R r a) (p₄ R r a) =
        {p₀ R r a, p₄ R r a} ∧
      ∀ (u : RepairPressure) (Y Z : ℝ), u.integral R r a Y Z =
        ((u.read R r).reduce R r Y Z).torque a ((R + r) * Y) := by
  filter_upwards [eventually_simple, eventually_reduced] with a hg hr R r hR h
  exact ⟨(hg R r hR h).1, (hg R r hR h).2, fun u Y Z => hr u R r Y Z hR h⟩

end RepairPressure
end UniqueCFT.Geometry
end
