module

public import UniqueCFT.Conformal.ObservationBoundSpin
public import NonzeroQFT.SelectionGibbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A projection need not match a lattice test site by site. The quadratic
form of the actual critical spin covariance controls the resulting error
without losing cancellations between different parity classes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (integral_spinCylinderObservable spinCorrelation)
open scoped RealInnerProductSpace

variable {S : Finset Site}

/-- Variance quadratic form on the finite set of observation sites. -/
def energy (ν : CriticalState) (u : ↥S → ℝ) : ℝ :=
  ∑ x, ∑ y, u x * u y * spinCorrelation ν (y.val - x.val)

theorem mass_pair (ν : CriticalState) (x y : ↥S) :
    (∑ ρ, mass ν S ρ * (value x ρ * value y ρ)) =
      spinCorrelation ν (y.val - x.val) :=
  (integral_spinCylinderObservable ν S (fun ρ => value x ρ * value y ρ)).symm.trans
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.correlate ν x.val y.val)

theorem energy_eq (ν : CriticalState) (u : ↥S → ℝ) :
    energy ν u = ∑ ρ, mass ν S ρ * project u ρ ^ 2 := by
  unfold energy project
  simp only [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Pattern S))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Pattern S))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mass_pair ν x y, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem energy_nonneg (ν : CriticalState) (u : ↥S → ℝ) : 0 ≤ energy ν u := by
  rw [energy_eq]
  exact Finset.sum_nonneg fun ρ _ => mul_nonneg (mass_nonneg ν S ρ) (sq_nonneg _)

/-- Cauchy–Schwarz on the finite pattern space, followed by the Lipschitz
bound for cosine. The site weights can be signed. -/
theorem cosine_error_sq (ν : CriticalState) (u w : ↥S → ℝ) :
    ((∑ ρ, mass ν S ρ * Real.cos (project u ρ)) -
      (∑ ρ, mass ν S ρ * Real.cos (project w ρ))) ^ 2 ≤ energy ν (u - w) := by
  rw [← Finset.sum_sub_distrib, energy_eq]
  simpa only [mass_sum, one_mul] using
    (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun ρ => mass ν S ρ * Real.cos (project u ρ) - mass ν S ρ * Real.cos (project w ρ))
      (f := mass ν S) (g := fun ρ => mass ν S ρ * project (u - w) ρ ^ 2)
      (fun ρ _ => mass_nonneg ν S ρ)
      (fun ρ _ => mul_nonneg (mass_nonneg ν S ρ) (sq_nonneg _))
      (fun ρ _ => by
        have he : project (u - w) ρ = project u ρ - project w ρ := by
          simp only [project, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [← mul_sub, mul_pow, he, ← mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (Real.abs_cos_sub_cos_le _ _)) (sq_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The only approximation cost is the covariance energy of the scalar
coefficient error, even for a masked signal that omits some of the sites. -/
theorem Captures.projectedCosine_error_sq {a : ℝ} {f : RealTest}
    (hf : Captures S a f) (ha : 0 < a) (ν : CriticalState) (p : NormalizationTest)
    (u : ↥S → E) (v : E) :
    (Mixture.projectedCosine (mass ν S) (Signal.linear u value) v -
      fieldCosine (normalizedFieldLaw ν p a) f) ^ 2 ≤
      energy ν (fun x : ↥S => ⟪u x, v⟫ - coefficient ν p a f x.val) := by
  rw [hf.cosine_eq ha ν p]
  simp only [Mixture.projectedCosine, inner_signal]
  exact cosine_error_sq ν (fun x => ⟪u x, v⟫) (fun x => coefficient ν p a f x.val)

end UniqueCFT.Observation.Spin
end
