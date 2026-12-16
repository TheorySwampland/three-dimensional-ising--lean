module

public import UniqueCFT.Entropy.StatePin
public import UniqueCFT.Entropy.Kosaki.GermPrediction
public import UniqueCFT.Entropy.Transfer.Product
import Mathlib.Tactic.Ring

/-!
# Finite spin predictors on a common coupling

For a binary field, conditioning a test of two finite records is exactly
averaging its first argument under the law pinned at the second. This
description also applies to records with overlap and to null outcomes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Kosaki Transfer

variable {ι : Type*}

theorem measurable_readPattern (s : Finset ι) : Measurable (readPattern s) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ι)

variable [DecidableEq ι] {s t : Finset ι} (ν : ProbabilityMeasure (ι → Bool))

theorem integral_pinned_records (g : Pattern s → Pattern t → ℝ) :
    (∫ x, g (readPattern s x) (readPattern t x) ∂ν.toMeasure) =
      ∑ y : Pattern t, weight ν y * ∑ i : Pattern s, weight (PinnedLaw ν y) i * g i y := by
  rw [atom_sum (readPattern s) (readPattern t) g]
  have hm (i : Pattern s) (y : Pattern t) :
      MeasurableSet {w | readPattern s w = i ∧ readPattern t w = y} :=
    (measurableSet_cylinder i).inter (measurableSet_cylinder y)
  have hi (i : Pattern s) (y : Pattern t) : Integrable
      ({w | readPattern s w = i ∧ readPattern t w = y}.indicator (fun _ => g i y))
        ν.toMeasure := (integrable_const _).indicator (hm i y)
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun i _ => hi i y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun i _ => hi i y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hm i y), smul_eq_mul, ← mul_assoc]
  change ν.toMeasure.real (cylinder i ∩ cylinder y) * _ = _
  rw [Set.inter_comm, ← weight_mul_pinned_apply]
  rfl

variable {ν} {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Z : α → (ι → Bool)} (hZ : MeasurePreserving Z μ ν.toMeasure)

/-- The closed span of all tests of these measured spin coordinates. -/
abbrev spinRecordSpace (s : Finset ι) :=
  recordSpace μ ((measurable_readPattern s).comp hZ.measurable)

theorem spin_projection {u : Lp ℝ 2 μ} (g : Pattern s → Pattern t → ℝ)
    (hu : u =ᵐ[μ] fun ω => g (readPattern s (Z ω)) (readPattern t (Z ω))) :
    (spinRecordSpace hZ t).starProjection u =
      recordMap μ ((measurable_readPattern t).comp hZ.measurable)
        (fun y => ∑ i, weight (PinnedLaw ν y) i * g i y) := by
  refine record_projection_eq_of_sample hZ (measurable_readPattern t)
    (F := fun x => g (readPattern s x) (readPattern t x))
    ((measurable_of_finite (Function.uncurry g)).comp
      ((measurable_readPattern s).prodMk (measurable_readPattern t))) hu _ ?_
  intro f
  rw [integral_pinned_records ν (fun (_ : Pattern s) y =>
    (∑ i, weight (PinnedLaw ν y) i * g i y) * f y),
    integral_pinned_records ν (fun i y => g i y * f y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, sum_weight, one_mul, Finset.sum_mul]
  simp only [mul_assoc]

end UniqueCFT.Entropy
end
