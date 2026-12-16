module

public import IsingI.SquareBubble
import IsingI.BoxHit.Contradiction
import IsingI.Ordinary
import IsingI.Wall
import IsingI.Wire
import IsingI.WireBound

/-! The marked-box estimate at record radii contradicts a failure of
the square-bubble bound. Both hit comparisons are finite-volume results. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem uniformBubble (ν : CriticalState) : UniformBubble ν :=
  uniformBubble_of_layer ν (wiredLayerBound ν) (WireBound.exists_leg ν)
    BoxHit.ordinaryComparison Wire.foldHit_le

/-- SM1. At every positive integer radius the bubble is comparable
to the square of the susceptibility divided by the volume scale. -/
theorem square_bubble (ν : CriticalState) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * boxSusceptibility ν n ^ 2 / (n : ℝ)^3 ≤ (∑ x ∈ box n, spinCorrelation ν x ^ 2) ∧
      (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤ C * boxSusceptibility ν n ^ 2 / (n : ℝ)^3 :=
  (uniformBubble ν).squareBubble

end IsingI
end
