module

public import NonzeroQFT.AtlasBoxPlus
public import NonzeroQFT.TorusBoundaryComparisonData

/-! Bond formula for the box Gibbs weight with prescribed exterior spins. -/

public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- The exterior-spin exponent sums precisely the oriented bonds touching the box. -/
theorem boxExteriorWeight_eq_bonds (r : ℕ) (β : ℝ) (b : Site → ℝ) (σ : BoxConfig r) :
    boxExteriorWeight r β b σ = Real.exp (β * ∑ e ∈ plusBoxBonds r,
      boxExteriorSpin r b σ e.1 * boxExteriorSpin r b σ (boxBondTarget e)) :=
  congrArg (fun y : ℝ => Real.exp (β * y)) (boxBond_touching_energy_eq r (boxExteriorSpin r b σ))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
