module

public import StressTensor.Mirror.Cell

/-! A single linear coefficient, independent of the chosen support,
the starting radius and the exterior radius. The estimates are only
asserted for finite readings in the designated reflection character. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing
open scoped Topology

structure Scalar (ν : CriticalState) (j : Unit.Channel) (δ : ℝ) where
  coeff : (SpinConfiguration → ℝ) →ₗ[ℝ] ℝ
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
    ∀ (S : Finset Site) (F : SpinConfiguration → ℝ) (hF : SpinLocal S F),
      Character j.frame F → Inside r S →
      |coeff F| ≤ C * r ^ 3 * ‖reading ν hF‖ ∧
      ∀ t : ℝ, r ≤ t → ‖forecast ν hF t - coeff F • forecast ν j.support t‖ ≤
        C * (r / t) ^ (3 + δ) * ‖reading ν hF‖

theorem Scalar.sub {ν : CriticalState} {j : Unit.Channel} {δ : ℝ} (q : Scalar ν j δ)
    (F G : SpinConfiguration → ℝ) :
    q.coeff (F-G) = q.coeff F - q.coeff G := map_sub q.coeff F G

end StressTensor.Mirror
end
