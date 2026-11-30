module

public import NonzeroQFT.SpinCylinder

/-! Covariance and positive association of finite spin observables. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- The expectation of a product minus the product of the individual expectations. -/
def spinCovariance (ν : ProbabilityMeasure SpinConfiguration) (F H : SpinConfiguration → ℝ) : ℝ :=
  (∫ σ, F σ * H σ ∂ν.toMeasure) - (∫ σ, F σ ∂ν.toMeasure) * (∫ σ, H σ ∂ν.toMeasure)

/-- The covariance of observables restricted to a common finite set of sites. -/
def cylinderCovariance (ν : ProbabilityMeasure SpinConfiguration) {S : Finset Site}
    (F H : (↥S → Bool) → ℝ) : ℝ :=
  spinCovariance ν (fun σ => F (fun i => σ i.val)) (fun σ => H (fun i => σ i.val))

/-- Increasing observables on a finite set of spins have nonnegative covariance. -/
def SpinPositiveAssociation (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ (S : Finset Site) (F H : (↥S → Bool) → ℝ), Monotone F → Monotone H →
    0 ≤ cylinderCovariance ν F H

private theorem cylinderCovariance_eq_sum (ν : ProbabilityMeasure SpinConfiguration)
    {S : Finset Site} (F H : (↥S → Bool) → ℝ) :
    cylinderCovariance ν F H =
      (∑ p : ↥S → Bool, ν.toMeasure.real {σ | ∀ i : ↥S, σ i.val = p i} * (F p * H p)) -
        (∑ p : ↥S → Bool, ν.toMeasure.real {σ | ∀ i : ↥S, σ i.val = p i} * F p) *
          (∑ p : ↥S → Bool, ν.toMeasure.real {σ | ∀ i : ↥S, σ i.val = p i} * H p) := by
  unfold cylinderCovariance spinCovariance
  rw [integral_spinCylinderObservable ν S (fun p => F p * H p), integral_spinCylinderObservable ν S F,
    integral_spinCylinderObservable ν S H]

theorem cylinderCovariance_add_left (ν : ProbabilityMeasure SpinConfiguration)
    {S : Finset Site} (F G H : (↥S → Bool) → ℝ) :
    cylinderCovariance ν (F + G) H = cylinderCovariance ν F H + cylinderCovariance ν G H := by
  simp only [cylinderCovariance_eq_sum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem cylinderCovariance_add_right (ν : ProbabilityMeasure SpinConfiguration)
    {S : Finset Site} (F G H : (↥S → Bool) → ℝ) :
    cylinderCovariance ν F (G + H) = cylinderCovariance ν F G + cylinderCovariance ν F H := by
  simp only [cylinderCovariance_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem cylinderCovariance_sub_left (ν : ProbabilityMeasure SpinConfiguration)
    {S : Finset Site} (F G H : (↥S → Bool) → ℝ) :
    cylinderCovariance ν (F - G) H = cylinderCovariance ν F H - cylinderCovariance ν G H := by
  simp only [cylinderCovariance_eq_sum, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

theorem cylinderCovariance_sub_right (ν : ProbabilityMeasure SpinConfiguration)
    {S : Finset Site} (F G H : (↥S → Bool) → ℝ) :
    cylinderCovariance ν F (G - H) = cylinderCovariance ν F G - cylinderCovariance ν F H := by
  simp only [cylinderCovariance_eq_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
