module

public import UniqueCFT.Lattice.Report.RegionVersion
import Mathlib.Algebra.BigOperators.Field

/-! Projection from a finite block to a smaller reading. Conditional on
the microscopic spins, the additional private coins integrate to one.
This identity also holds after revealing arbitrary exterior records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I A B : Type} [DecidableEq I] {s t : Finset I}

def restrictReading (h : s ⊆ t) (f : (↥s → A) → ℝ) (x : ↥t → A) : ℝ :=
  f (fun i => x ⟨i.val,h i.property⟩)

variable [Fintype A] [Fintype B] (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)

theorem conditional_average [MeasurableSpace A] [MeasurableSingletonClass A]
    (σ : SpinConfiguration) (s : Finset I) (f : (↥s → A) → ℝ) :
    (∫ x, f (s.restrict x) ∂conditional K σ) =
      ((array fun i : ↥s => K i.val).kernel σ).mean f := by
  rw [conditional, integral_restrict_infinitePi (X := fun _ : I => A) (s := s) _
    (measurable_of_finite f).aestronglyMeasurable, ← Law.array_measure, Law.integral_eq_mean]
  rfl

theorem projection_average (h : s ⊆ t) (f : (↥s → A) → ℝ) (σ : SpinConfiguration) :
    ((array fun i : ↥t => K i.val).kernel σ).mean (restrictReading h f) =
      ((array fun i : ↥s => K i.val).kernel σ).mean f := by
  let _ : MeasurableSpace A := ⊤
  rw [← conditional_average, ← conditional_average]
  rfl

omit [DecidableEq I] in
theorem conditioned_mean (s : Finset I) (a : I → A) (J : Instrument B) (f : B → ℝ) :
    (conditioned K ν s a J).mean f =
      (∫ σ, likelihood K s a σ * (J.kernel σ).mean f ∂ν.toMeasure) /
      (∫ σ, likelihood K s a σ ∂ν.toMeasure) := by
  have h (b : B) (_ : b ∈ Finset.univ) :
      Integrable (fun σ => likelihood K s a σ * ((J.kernel σ).mass b * f b)) ν.toMeasure := by
    simp only [← mul_assoc]
    exact (likelihood_mul_integrable K ν s a J b).mul_const _
  simp only [Law.mean, conditioned, Finset.mul_sum, integral_finsetSum _ h,
    Finset.sum_div, div_mul_eq_mul_div, ← integral_mul_const, mul_assoc]

theorem block_mean_projection (h : s ⊆ t) (f : (↥s → A) → ℝ) (u : Finset I) (a : I → A) :
    (blockLaw K ν t u a).mean (restrictReading h f) =
      (conditioned K ν u a (array fun i : ↥s => K i.val)).mean f := by
  rw [blockLaw, conditioned_mean, conditioned_mean]
  simp_rw [projection_average K h f]

end UniqueCFT.Report.Instrument
end
