module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The expectation of an observable depending on finitely many spins. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory
open scoped BigOperators

/-- Every real observable of finitely many spins is integrable under a spin law. -/
theorem integrable_spinCylinderObservable (ν : ProbabilityMeasure SpinConfiguration)
    (s : Finset Site) (F : (↥s → Bool) → ℝ) :
    Integrable (fun σ : SpinConfiguration => F (fun i => σ i.val)) ν.toMeasure := by
  let restrict (σ : SpinConfiguration) (i : ↥s) := σ i.val
  have hr : Measurable restrict := Measurable.of_eval fun i => measurable_pi_apply i.val
  exact (Integrable.of_finite (f := F) (μ := ν.toMeasure.map restrict)).comp_measurable hr

/-- Integrating a finite spin observable amounts to weighting each spin pattern by its
cylinder probability. -/
theorem integral_spinCylinderObservable (ν : ProbabilityMeasure SpinConfiguration)
    (s : Finset Site) (F : (↥s → Bool) → ℝ) :
    (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure) =
      ∑ p : (↥s → Bool), ν.toMeasure.real {σ | ∀ i : ↥s, σ i.val = p i} * F p := by
  let restrict (σ : SpinConfiguration) (i : ↥s) : Bool := σ i.val
  have hrestrict : Measurable restrict := Measurable.of_eval fun i => measurable_pi_apply i.val
  let μ := ν.toMeasure.map restrict
  let _ : IsFiniteMeasure μ := ν.toMeasure.isFiniteMeasure_map restrict
  calc
    (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure) = ∫ p, F p ∂μ :=
      (integral_map hrestrict.aemeasurable (measurable_of_countable F).aestronglyMeasurable).symm
    _ = ∑ p : (↥s → Bool), μ.real {p} • F p := integral_fintype Integrable.of_finite
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      have hfiber : restrict ⁻¹' {p} = {σ | ∀ i : ↥s, σ i.val = p i} := by
        ext σ
        simp [restrict, funext_iff]
      rw [smul_eq_mul, measureReal_def, measureReal_def, Measure.map_apply hrestrict
        (MeasurableSet.singleton p), hfiber]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
