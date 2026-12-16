module

public import UniqueCFT.Geometry.ArcWedge

/-! The finite sine replacement identity. The two sweep errors occur
only after subtraction. In particular the straight sweep slope may
diverge along the limiting filter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory

/-- The two-sided endpoint reading also uses the straight deficit δ.
Its multiplier is the sum of the two physical radii. -/
structure SineReference extends SineWedge where
  factor : ℝ
  factor_nonneg : 0 ≤ factor
  δ : ℝ → ℝ
  straight : IntervalIntegrable (fun φ => sin φ * δ φ) volume 0 (π / 2)
  total : (∫ φ in (0 : ℝ)..(π / 2), 2 * (N * s) ^ 2 * (sin φ * δ φ)) = N * s * slope

namespace SineReference

/-- Reduced sine excess of the reference graph. -/
def excess (u : SineReference) : ℝ := u.factor * (u.reference - u.bulk)

/-- The full force with the same radius multiplier. -/
def full (u : SineReference) : ℝ := u.factor * u.force

/-- First signed quantity in (85), weighted for the common radius test. -/
def sweep (u : SineReference) : ℝ :=
  u.factor / (2 * u.s) *
    ((∫ φ in (u.β / 2)..(π / 2), 2 * (u.N * u.s) ^ 2 * (sin φ * u.δ φ)) -
      u.N * u.s * u.pair)

/-- Isolated wedge error in (85), with the same radius test. -/
def wedge (u : SineReference) : ℝ :=
  u.factor / u.s * ((u.N * u.s) ^ 2 *
    ∫ φ in (0 : ℝ)..(u.β / 2), sin φ * (u.e φ - u.δ φ))

/-- Work charged to the discarded part, including the outer ray. -/
def cost (u : SineReference) : ℝ :=
  u.factor * (4 * u.work / (u.s * u.β))

/-- Exact split before testing. The full straight sweep integral is
eliminated using its total, with no discarded multiple of the slope. -/
theorem split (u : SineReference) :
    u.excess - u.full = u.wedge - u.sweep - u.factor * (u.force - u.near) := by
  have hβ : 0 ≤ u.β / 2 := by linarith [u.β_pos]
  have hπ : u.β / 2 ≤ π / 2 := by linarith [u.β_lt]
  have hp := hβ.trans hπ
  have h₁ : IntervalIntegrable (fun φ => sin φ * u.δ φ) volume 0 (u.β / 2) := by
    apply u.straight.mono_set
    rw [Set.uIcc_of_le hβ, Set.uIcc_of_le hp]
    exact Set.Icc_subset_Icc le_rfl hπ
  have h₂ : IntervalIntegrable (fun φ => sin φ * u.δ φ) volume (u.β / 2) (π / 2) := by
    apply u.straight.mono_set
    rw [Set.uIcc_of_le hπ, Set.uIcc_of_le hp]
    exact Set.Icc_subset_Icc hβ le_rfl
  have ht := u.total
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h₁.const_mul _) (h₂.const_mul _), intervalIntegral.integral_const_mul] at ht
  have hs := u.s_pos.ne'
  simp only [excess, full, SineWedge.reference_eq, SineWedge.bulk, wedge, sweep, mul_sub (sin _),
    intervalIntegral.integral_sub u.isolated h₁, eq_sub_of_add_eq' ht]
  field_simp
  ring

/-- The local approximation to the tested sine error is accurate to
within the explicit work estimate. -/
theorem bound (u : SineReference) :
    |u.wedge - u.sweep - (u.excess - u.full)| ≤ u.cost := by
  rw [u.split, sub_sub_cancel, abs_mul, abs_of_nonneg u.factor_nonneg, cost]
  apply mul_le_mul_of_nonneg_left _ u.factor_nonneg
  rw [le_div_iff₀ (mul_pos u.s_pos u.β_pos), mul_comm]
  exact u.toArcTail.truncation

end SineReference
end UniqueCFT.Geometry
end
