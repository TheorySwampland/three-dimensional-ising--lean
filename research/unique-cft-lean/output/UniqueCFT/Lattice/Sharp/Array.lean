module

public import UniqueCFT.Lattice.Sharp.Posterior
public import UniqueCFT.Lattice.Observation.ArrayLaw

/-!
# Injective observation families as site arrays

Extend the selected directions by zero on every unsensed vertex. This
preserves both the signal and the posterior random field. The same
physical site list can therefore be used in every sufficiently large
free domain.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open scoped Classical RealInnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation UniqueCFT.Overlap

variable {D : Finset Site} {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → ↥D) (w : ι → E)

/-- Extend a linear observation to all sites, including zero directions. -/
def siteArray (i : ↥D) := ∑ j, if a j = i then w j else 0

omit [InnerProductSpace ℝ E] in
theorem siteArray_at (ha : Function.Injective a) (j : ι) :
    siteArray a w (a j) = w j := by
  simp [siteArray, ha.eq_iff]

omit [InnerProductSpace ℝ E] in
theorem siteArray_zero {i : ↥D} (hi : i ∉ Set.range a) : siteArray a w i = 0 := by
  exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi ⟨j, h⟩

theorem siteArray_orthogonal (ha : Function.Injective a) (hw : Signal.Orthogonal w) :
    Signal.Orthogonal (siteArray a w) := by
  intro i j hij
  by_cases hi : i ∈ Set.range a
  · obtain ⟨u, rfl⟩ := hi
    by_cases hj : j ∈ Set.range a
    · obtain ⟨v, rfl⟩ := hj
      rw [siteArray_at _ _ ha, siteArray_at _ _ ha]
      exact hw (fun h => hij (congrArg a h))
    · simp [siteArray_zero a w hj]
  · simp [siteArray_zero a w hi]

theorem siteArray_field : Gibbs.field id (siteArray a w) = Gibbs.field a w := by
  funext y i
  rw [field_id, siteArray, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : a j = i <;> simp [hj]

theorem siteArray_signal : inputSignal (siteArray a w) = Signal.linear w (Gibbs.spin a) := by
  funext σ
  simp only [inputSignal, Signal.linear, siteArray, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

theorem fieldLaw_eq_arrayFieldLaw [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    fieldLaw a w = Gibbs.arrayFieldLaw (siteArray a w) (siteArray a w) := by
  rw [Gibbs.arrayFieldLaw, inputLaw, siteArray_field, siteArray_signal]
  rfl

end UniqueCFT.Sharp

end
