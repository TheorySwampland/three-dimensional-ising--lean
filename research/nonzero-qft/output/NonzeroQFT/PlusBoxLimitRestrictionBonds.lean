module

public import NonzeroQFT.AtlasBoxPlus
public import NonzeroQFT.TorusBoundaryComparisonData

/-! The positively oriented bond sum for a cube with prescribed exterior values. -/

public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- The prescribed exterior values give an interaction on every oriented bond touching the cube. -/
theorem boxExteriorWeight_eq_bonds (r : ℕ) (β : ℝ) (b : Site → ℝ) (σ : BoxConfig r) :
    boxExteriorWeight r β b σ = Real.exp (β * ∑ e ∈ plusBoxBonds r,
      boxExteriorSpin r b σ e.1 * boxExteriorSpin r b σ (boxBondTarget e)) :=
  congrArg (fun y : ℝ => Real.exp (β * y)) (boxBond_touching_energy_eq r (boxExteriorSpin r b σ))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
