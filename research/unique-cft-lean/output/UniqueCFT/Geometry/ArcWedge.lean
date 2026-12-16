module

public import UniqueCFT.Geometry.ArcTail

/-! The local wedge data common to the one-sided lattice bound and
the two-sided endpoint comparison. This part does not require an
angular profile from an infinite straight sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory

/-- The isolated wedge has deficit e and its two-wing counterpart has
deficit e + gap. The scalar rates are measured in lattice units. -/
structure SineWedge extends ArcTail where
  e : ℝ → ℝ
  slope : ℝ
  pair : ℝ
  isolated : IntervalIntegrable (fun φ => sin φ * e φ) volume 0 (β / 2)

namespace SineWedge

/-- Disk pressure Λ as a difference of straight readings. -/
def bulk (u : SineWedge) : ℝ := u.N / 2 * (u.slope - u.pair)

/-- Reading on the reference contact retaining the first half-angle. -/
def reference (u : SineWedge) : ℝ :=
  u.N ^ 2 * u.s * ∫ φ in (0 : ℝ)..(u.β / 2), sin φ * (u.e φ + u.gap φ)

theorem reference_eq (u : SineWedge) :
    u.reference = u.N ^ 2 * u.s * (∫ φ in (0 : ℝ)..(u.β / 2), sin φ * u.e φ) + u.near := by
  simp only [reference, ArcTail.near, mul_add (sin _),
    intervalIntegral.integral_add u.isolated (ArcTail.left u.β_pos.le u.sine)]
  ring

end SineWedge
end UniqueCFT.Geometry
end
