module

public import IsingI.FourPoint.Bound
public import IsingI.BoxHit.Definition

/-! Relative radii of a labelled quartet. Rounding both scales up to two
allows all coincidences, including a tuple supported at one vertex. -/

@[expose] public section
noncomputable section
namespace IsingI.Shape

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Only three of the distance comparisons from the closest-pair
ordering are needed. -/
def Ordered (z : Fin 4 → Site) : Prop :=
  latticeRadius (z 1 - z 0) ≤ latticeRadius (z 2 - z 0) ∧
  latticeRadius (z 2 - z 0) ≤ latticeRadius (z 3 - z 0) ∧
  latticeRadius (z 1 - z 0) ≤ latticeRadius (z 3 - z 1)

/-- Radius for the first three endpoints. -/
def R (z : Fin 4 → Site) : ℕ := max 2 (latticeRadius (z 2 - z 0))

/-- Radius for the last endpoint. -/
def T (z : Fin 4 → Site) : ℕ := max 2 (latticeRadius (z 3 - z 0))

/-- Mean correlation at the scale of each endpoint. -/
def leg (ν : CriticalState) (z : Fin 4 → Site) (i : Fin 4) : ℝ :=
  if i = 3 then BoxHit.density ν (T z) else BoxHit.density ν (R z)

theorem two_le_R (z : Fin 4 → Site) : 2 ≤ R z := le_max_left _ _
theorem two_le_T (z : Fin 4 → Site) : 2 ≤ T z := le_max_left _ _

theorem R_pos (z : Fin 4 → Site) : 0 < R z := lt_of_lt_of_le (by decide) (two_le_R z)
theorem T_pos (z : Fin 4 → Site) : 0 < T z := lt_of_lt_of_le (by decide) (two_le_T z)

theorem Ordered.R_le_T {z : Fin 4 → Site} (h : Ordered z) : R z ≤ T z :=
  max_le_max le_rfl h.2.1

theorem leg_pos (ν : CriticalState) (z : Fin 4 → Site) (i : Fin 4) : 0 < leg ν z i := by
  unfold leg
  split
  · exact BoxHit.density_pos ν (T_pos z)
  · exact BoxHit.density_pos ν (R_pos z)

end IsingI.Shape
end
