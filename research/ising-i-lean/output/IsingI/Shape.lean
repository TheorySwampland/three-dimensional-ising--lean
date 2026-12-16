module

public import IsingI.BubbleDefinition
public import IsingI.Shape.Definition
public import IsingI.Shape.Ordered
public import IsingI.Shape.Permutation

/-! Four-point comparison for all lattice configurations from the
uniform square bubble estimate. No assumption separates the sites. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTModel.Ising3D QFTModel.Ising3D.StatisticalMechanics

/-- The constant is independent of the positions and of all length
ratios. The upper bound uses only the finite switching identity. -/
theorem four_point_comparison_of_bubble (ν : CriticalState) (hb : UniformBubble ν) :
    ∃ c > (0 : ℝ), ∀ x : Fin 4 → Site,
      let P := minimumPairingProduct ν x
      let J := -spinFourthCumulant ν x / 2
      c * P ≤ J ∧ J ≤ P := by
  obtain ⟨C, hC, hB⟩ := hb
  obtain ⟨c, hc, h⟩ := Shape.ordered_comparison ν hC
  refine ⟨c, hc, ?_⟩
  intro x
  obtain ⟨y, hy, hD, hP⟩ := Shape.exists_ordered ν x
  simp only [Shape.minimumPairingProduct_eq, Shape.neg_spinFourthCumulant_eq, ← hD, ← hP]
  exact h y hy (hB _ (Shape.two_le_R y))

/-- Strict negativity of the fourth cumulant and the pointwise upper
bound require no square bubble hypothesis. -/
theorem four_point_bounds (ν : CriticalState) (x : Fin 4 → Site) :
    0 < -spinFourthCumulant ν x / 2 ∧
      -spinFourthCumulant ν x / 2 ≤ minimumPairingProduct ν x := by
  rw [Shape.neg_spinFourthCumulant_eq, Shape.minimumPairingProduct_eq]
  exact ⟨div_pos (spinDeficit_pos ν x) (by norm_num), by linarith only [spinDeficit_le_minPair ν x]⟩

/-- A coincident pair makes the upper bound exact. -/
theorem four_point_eq_of_repeat (ν : CriticalState) (x : Fin 4 → Site)
    (h : ¬ Function.Injective x) :
    -spinFourthCumulant ν x / 2 = minimumPairingProduct ν x := by
  rw [Shape.neg_spinFourthCumulant_eq, Shape.minimumPairingProduct_eq,
    Shape.spinDeficit_eq_of_repeat ν x h]
  ring

end IsingI
end
