module

public import UniqueCFT.Geometry.ArcCap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The pressure on the moving cap versus the pressure of its full
disk. A single sine integral cancels the two perimeter terms exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open MeasureTheory Real

/-- Root pressure at angular distance φ from the inner contact. -/
structure CapPressure where
  H : ℝ → ℝ
  weighted : IntervalIntegrable (fun φ => sin φ * H φ) volume 0 π

namespace CapPressure

/-- Disk-relative deficit on the cap, expressed in physical units. -/
def relative (q : CapPressure) (N r h : ℝ) : Cap where
  deficit φ := N ^ 2 * r * (h - q.H φ)
  weighted := by
    have hi : IntervalIntegrable sin volume 0 π := continuous_sin.intervalIntegrable _ _
    convert ((hi.mul_const h).sub q.weighted).const_mul (N ^ 2 * r) using 1
    ext φ
    ring

/-- Velocity contribution from the cap rotating at unit angular speed
about the center of the inner disk. -/
def speed (q : CapPressure) (N R r : ℝ) : ℝ :=
  (R + r) * N ^ 2 * r * ∫ φ in (0 : ℝ)..π, sin φ * q.H φ

theorem total (q : CapPressure) (N r h : ℝ) :
    (q.relative N r h).total =
      N ^ 2 * r * (2 * h - ∫ φ in (0 : ℝ)..π, sin φ * q.H φ) := by
  have hi : IntervalIntegrable sin volume 0 π := continuous_sin.intervalIntegrable _ _
  have he : (q.relative N r h).density =
      fun φ => N ^ 2 * r * (sin φ * h - sin φ * q.H φ) := by
    ext φ
    simp only [Cap.density, relative]
    ring
  rw [Cap.total, he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi.mul_const h) q.weighted,
    intervalIntegral.integral_mul_const, integral_sin, cos_zero, cos_pi]
  ring

/-- The angular derivative in (7) at zero straight length. The bulk
pressure is N(Nrh−τ), with no estimate on its size. -/
theorem speed_sub (q : CapPressure) (N R r h τ : ℝ) :
    q.speed N R r - (2 * π * τ * N * R + 2 * π * τ * N * (R + 2 * r)) / (2 * π) =
      (R + r) * (2 * (N * (N * r * h - τ)) - (q.relative N r h).total) := by
  rw [speed, total]
  have hπ := pi_pos.ne'
  field_simp
  ring

end CapPressure
end UniqueCFT.Geometry
end
