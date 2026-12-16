module

public import UniqueCFT.Entropy.State
public import Mathlib.Probability.ConditionalProbability

/-!
# Reading a classical spin record

Conditioning on a null pattern returns the all-false point mass. This
choice makes iterated conditioning exact on every pattern. All identities
involving an average weight such null outcomes by zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory
open scoped Classical

variable {ι : Type*} {s t u : Finset ι} (ν : ProbabilityMeasure (ι → Bool))

/-- Probability of the displayed record. -/
def weight (p : Pattern s) : ℝ := ν.toMeasure.real (cylinder p)

theorem weight_nonneg (p : Pattern s) : 0 ≤ weight ν p := measureReal_nonneg

/-- Fixed fallback law for records of probability zero. -/
def nullPin (ι : Type*) : ProbabilityMeasure (ι → Bool) :=
  ⟨Measure.dirac (fun _ => false), inferInstance⟩

def positivePin (p : Pattern s) (h : weight ν p ≠ 0) :
    ProbabilityMeasure (ι → Bool) :=
  ⟨ProbabilityTheory.cond ν.toMeasure (cylinder p),
    ProbabilityTheory.cond_isProbabilityMeasure ((measureReal_ne_zero_iff).mp h)⟩

/-- Law after observing the spins in the record. -/
def PinnedLaw (p : Pattern s) : ProbabilityMeasure (ι → Bool) :=
  if h : weight ν p = 0 then nullPin ι else positivePin ν p h

theorem pinned_of_zero (p : Pattern s) (h : weight ν p = 0) :
    PinnedLaw ν p = nullPin ι := by
  rw [PinnedLaw, dite_eq_left h]

theorem pinned_toMeasure (p : Pattern s) (h : weight ν p ≠ 0) :
    (PinnedLaw ν p).toMeasure = ProbabilityTheory.cond ν.toMeasure (cylinder p) := by
  rw [PinnedLaw, dite_eq_right h]
  rfl

theorem pinned_apply (p : Pattern s) (h : weight ν p ≠ 0) (E : Set (ι → Bool)) :
    (PinnedLaw ν p).toMeasure.real E = ν.toMeasure.real (cylinder p ∩ E) / weight ν p := by
  rw [pinned_toMeasure ν p h, measureReal_def,
    ProbabilityTheory.cond_apply (measurableSet_cylinder p), ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul, weight, measureReal_def, measureReal_def]

theorem weight_mul_pinned_apply (p : Pattern s) (E : Set (ι → Bool)) :
    weight ν p * (PinnedLaw ν p).toMeasure.real E = ν.toMeasure.real (cylinder p ∩ E) := by
  by_cases h : weight ν p = 0
  · rw [h, zero_mul]
    exact ((measureReal_eq_zero_iff).mpr (measure_mono_null Set.inter_subset_left
      ((measureReal_eq_zero_iff).mp h))).symm
  rw [pinned_apply ν p h, mul_div_cancel₀ _ h]

@[simp] theorem cylinder_empty (p : Pattern (∅ : Finset ι)) : cylinder p = Set.univ := by
  ext ω
  exact iff_true_intro (funext fun i => (Finset.notMem_empty i.val i.prop).elim)

@[simp] theorem weight_empty (p : Pattern (∅ : Finset ι)) : weight ν p = 1 := by
  simp [weight]

@[simp] theorem pinned_empty (p : Pattern (∅ : Finset ι)) : PinnedLaw ν p = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [pinned_toMeasure ν p (by simp), cylinder_empty, ProbabilityTheory.cond_univ]

@[simp] theorem pinned_nullPin (p : Pattern s) : PinnedLaw (nullPin ι) p = nullPin ι := by
  by_cases h : weight (nullPin ι) p = 0
  · exact pinned_of_zero _ p h
  have hm : (fun _ : ι => false) ∈ cylinder p := by
    by_contra h'
    apply h
    rw [weight, nullPin, ProbabilityMeasure.coe_mk, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_cylinder p), Set.indicator_of_notMem h']
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [pinned_toMeasure _ p h, nullPin, ProbabilityMeasure.coe_mk]
  ext E hE
  rw [ProbabilityTheory.cond_apply (measurableSet_cylinder p),
    Measure.dirac_apply' _ (measurableSet_cylinder p),
    Measure.dirac_apply' _ ((measurableSet_cylinder p).inter hE), Measure.dirac_apply' _ hE]
  simp [Set.indicator_apply, hm]

variable [DecidableEq ι]

theorem sum_weight (s : Finset ι) : ∑ p : Pattern s, weight ν p = 1 := by
  simpa [weight] using sum_inter_cylinder ν s MeasurableSet.univ

theorem weight_split (hd : Disjoint s t) (hu : s ∪ t = u) (p : Pattern s) (q : Pattern t) :
    weight ν ((split hd hu).symm (p, q)) = weight ν p * weight (PinnedLaw ν p) q := by
  rw [weight, cylinder_split_symm]
  exact (weight_mul_pinned_apply ν p (cylinder q)).symm

theorem pinned_pinned (hd : Disjoint s t) (hu : s ∪ t = u) (p : Pattern s) (q : Pattern t) :
    PinnedLaw (PinnedLaw ν p) q = PinnedLaw ν ((split hd hu).symm (p, q)) := by
  by_cases hp : weight ν p = 0
  · rw [pinned_of_zero ν ((split hd hu).symm (p, q)) (by rw [weight_split, hp, zero_mul]),
      pinned_of_zero ν p hp, pinned_nullPin]
  by_cases hq : weight (PinnedLaw ν p) q = 0
  · rw [pinned_of_zero ν ((split hd hu).symm (p, q)) (by rw [weight_split, hq, mul_zero]), pinned_of_zero _ q hq]
  apply ProbabilityMeasure.toMeasure_injective
  rw [pinned_toMeasure _ q hq, pinned_toMeasure ν p hp,
    pinned_toMeasure ν ((split hd hu).symm (p, q)) (by rw [weight_split]; exact mul_ne_zero hp hq),
    cylinder_split_symm, ProbabilityTheory.cond_cond_eq_cond_inter
      (measurableSet_cylinder p) (measurableSet_cylinder q)]

end UniqueCFT.Entropy
end
