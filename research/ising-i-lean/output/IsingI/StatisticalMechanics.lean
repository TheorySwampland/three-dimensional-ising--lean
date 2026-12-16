module

public import IsingI.Shape
public import IsingI.Gap

/-! Lattice consequences of the square-bubble bound. The pointwise
comparison and the smeared gap have separate proofs. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTModel.Ising3D QFTModel.Ising3D.StatisticalMechanics

/-- SM2. The comparison constant is uniform in the geometry and scale of
the configuration. Coincident sites are allowed. -/
theorem four_point_comparison (ν : CriticalState) :
    ∃ c > (0 : ℝ), ∀ x : Fin 4 → Site,
      let P := minimumPairingProduct ν x
      let J := -spinFourthCumulant ν x / 2
      c * P ≤ J ∧ J ≤ P :=
  four_point_comparison_of_bubble ν (uniformBubble ν)

end IsingI
end
