module

public import StressTensor.IsingIII.Fluctuation.Move

/-! Uniform activity and locality of arbitrary fixed-radius blocks. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Block

open QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation (toggle)

/-- Separation of block centers in the coordinate metric. -/
def apart (R : ℕ) (p q : Site) : Prop := ∃ i, 4 * (R : ℤ) + 4 < |p i - q i|

/-- All spins of the change lie in the radius-`R` cube about `p`. -/
def inside (R : ℕ) (p : Site) (S : Finset Site) : Prop :=
  ∀ x ∈ S, ∀ i, |x i - p i| ≤ (R : ℤ)

/-- A gap can be obtained in every configuration. The change may depend on it. -/
def Active (R : ℕ) (X : SpinConfiguration → ℝ) (d : ℝ) (p : Site) : Prop :=
  ∀ σ, ∃ S : Finset Site, inside R p S ∧ d ≤ |X σ - X (toggle S σ)|

/-- Changes in separated cubes leave one another's increments unchanged. -/
def LocalIncrement (R : ℕ) (X : SpinConfiguration → ℝ) : Prop :=
  ∀ ⦃p q : Site⦄ ⦃S U : Finset Site⦄, apart R p q → inside R p S → inside R q U →
    ∀ σ, X (toggle U σ) - X (toggle S (toggle U σ)) = X σ - X (toggle S σ)

end StressTensor.IsingIII.Covariance.Template.Block
end
