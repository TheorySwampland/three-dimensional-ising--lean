module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact angular decomposition of the moving semicircle into its
two contacts and the remaining interior. The lower contact is read
in the reflected angle, on the same active radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory Set

/-- The pressure deficit on the active cap includes the physical factor
N²r but not the sine weight or the radial lever R+r. -/
structure Cap where
  deficit : ℝ → ℝ
  weighted : IntervalIntegrable (fun φ => sin φ * deficit φ) volume 0 π

namespace Cap

def density (q : Cap) (φ : ℝ) : ℝ := sin φ * q.deficit φ

def total (q : Cap) : ℝ := ∫ φ in (0 : ℝ)..π, q.density φ

def upper (q : Cap) (β : ℝ) : ℝ := ∫ φ in (0 : ℝ)..(β / 2), q.density φ

def lower (q : Cap) (β : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(β / 2), sin φ * q.deficit (π - φ)

def interior (q : Cap) (β : ℝ) : ℝ := ∫ φ in (β / 2)..(π - β / 2), q.density φ

theorem between (q : Cap) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b) :
    IntervalIntegrable q.density volume a b := by
  apply q.weighted.mono_set
  rw [uIcc_of_le hab, uIcc_of_le pi_pos.le]
  exact Icc_subset_Icc ha hb

theorem reflect (q : Cap) (a b : ℝ) :
    (∫ φ in a..b, sin φ * q.deficit (π - φ)) =
      ∫ φ in (π - b)..(π - a), q.density φ := by
  rw [← intervalIntegral.integral_comp_sub_left q.density]
  simp only [density, sin_pi_sub]

theorem lower_eq (q : Cap) (β : ℝ) :
    q.lower β = ∫ φ in (π - β / 2)..π, q.density φ := by
  rw [lower, reflect, sub_zero]

/-- Exact cap partition, including the zero-angle case. -/
theorem split (q : Cap) {β : ℝ} (hb : 0 ≤ β) (hp : β ≤ π) :
    q.total = q.interior β + (q.upper β + q.lower β) := by
  have h₁ := q.between (a := 0) (b := β / 2) le_rfl (by linarith) (by linarith)
  have h₂ := q.between (a := β / 2) (b := π - β / 2) (by linarith) (by linarith) (by linarith)
  have h₃ := q.between (a := π - β / 2) (b := π) (by linarith) le_rfl (by linarith)
  rw [total, interior, upper, lower_eq, add_left_comm, ← add_assoc,
    intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃]

/-- Removing a larger contact window deletes two polar shells. -/
theorem interior_diff (q : Cap) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    q.interior a - q.interior b =
      (∫ φ in (a / 2)..(b / 2), q.density φ) +
      ∫ φ in (a / 2)..(b / 2), sin φ * q.deficit (π - φ) := by
  have h₁ := q.between (a := a / 2) (b := b / 2) (by linarith) (by linarith) (by linarith)
  have h₂ := q.between (a := b / 2) (b := π - b / 2) (by linarith) (by linarith) (by linarith)
  have h₃ := q.between (a := π - b / 2) (b := π - a / 2) (by linarith) (by linarith) (by linarith)
  rw [interior, interior, reflect, ← intervalIntegral.integral_add_adjacent_intervals
    (h₁.trans h₂) h₃, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  ring

end Cap
end UniqueCFT.Geometry
end
