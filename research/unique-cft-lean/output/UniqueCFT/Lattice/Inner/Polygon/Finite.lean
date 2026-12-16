module

public import UniqueCFT.Lattice.Inner.Polygon.SquareBound
public import UniqueCFT.Lattice.Inner.Rectangle.Finite

/-! Physical polygon reduction. The uniform square estimate now holds
for every critical state using the original finite-rectangle bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

open UniqueCFT.Entropy.Sweep.Inner.Polygon PolygonLabel

variable {ν : CriticalState} {n₀ n₁ : ℕ} {α p γ E K A ρ C η : ℝ}

theorem exists_squareBudget (ν : CriticalState) (hα : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ SquareBudget ν α D := by
  obtain ⟨D,hD,hf⟩ := finite_rectangle ν
  exact ⟨_,mul_nonneg zero_le_two (rectangleFactor_nonneg α hD),square_of_finite hf hD hα⟩

theorem RadialBudget.physical (he : RadialBudget ν α p γ E n₀)
    (hs : SeamBudget ν uniform α A K ρ n₁)
    (hr : PolygonRange α p γ A K ρ) (hE : 0 ≤ E)
    (hα : α ≤ 1/8) (hγ : γ ≤ 1/4) (hρ : ρ ≤ π/2) (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L := by
  obtain ⟨_,hD,hf⟩ := finite_rectangle ν
  exact he.bounds hf hs hr hE hD hα hγ hρ hc


end UniqueCFT.Selection.FiniteArm
end
