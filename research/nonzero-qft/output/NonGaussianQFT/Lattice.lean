module

public import NonzeroQFT.SelectionInput

/-! Two finite-scale estimates for detecting a non-Gaussian critical tangent. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- Along arbitrarily large scales the squared susceptibility beats a power
strictly above the volume exponent. Only unboundedness of this ratio is used. -/
def HasSupervolumeSusceptibility (ν : CriticalState) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ B : ℝ, ∃ n : ℕ,
    B < boxSusceptibility ν n ^ 2 / (n : ℝ) ^ (3 + δ)

/-- A finite weighted sum of spins in lattice units. -/
def latticeObservable (S : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration) : ℝ :=
  ∑ x ∈ S, f x * spinValue σ x

/-- A fourth cumulant bound in terms of the bubble sum on the support.
This weaker, division-free form of the current inequality results from using
unit visit weights and Cauchy–Schwarz for the pair of vectors `f` and `G f`. -/
def HasFourthCumulantBound (ν : CriticalState) : Prop :=
  ∀ (S : Finset Site) (f : Site → ℝ), (∀ x ∈ S, 0 ≤ f x) →
    let V := ∫ σ, latticeObservable S f σ ^ 2 ∂ν.val.toMeasure
    V ^ 4 ≤ 9 * (∑ x ∈ S, f x ^ 2) ^ 2 *
      (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x) ^ 2) *
      (3 * V ^ 2 - ∫ σ, latticeObservable S f σ ^ 4 ∂ν.val.toMeasure)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
