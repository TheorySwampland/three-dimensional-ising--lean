module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
public import NonzeroQFT.EuclideanPullback

/-! Proper rotations tested on compact smearings away from all coincidence diagonals. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- Proper rotations preserve the joint distribution on compact tests whose closed support
lies entirely in the space of distinct labelled insertions. -/
def SeparatedRotationInvariant (M : MomentDistribution) : Prop :=
  ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1), Q.det = 1 →
    ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
        M n (rotationTestCLM Q hQ f) = M n f

end ConstructiveQFT.Model.Ising3D.ScalingLimit
