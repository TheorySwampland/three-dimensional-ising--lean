module

public import UniqueCFT.Lattice.Contact.FieldProduct
public import UniqueCFT.Lattice.ExternalField.BandMeasurable

/-! Deleting unused report coordinates leaves the expected cost unchanged.
The graph and its spin law remain fixed throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Observation Observation.Gibbs Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace

variable {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Keep the chosen directions and replace all others by zero. -/
def mask (v : ι → E) (S : Finset ι) (i : ι) : E := if i ∈ S then v i else 0

theorem orthogonal_mask {v : ι → E} (hv : Signal.Orthogonal v) (S : Finset ι) :
    Signal.Orthogonal (mask v S) := by
  intro i j hij
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [mask, hi, hj, hv hij]

variable {D U : Finset Site}

theorem inner_inputSignal_mask {a : E} {u : ↥U → E} {T : Finset ↥U}
    (he : ∀ j ∉ T, ⟪a, u j⟫ = 0) (σ : ↥U → Bool) :
    ⟪a, inputSignal u σ⟫ = ⟪a, inputSignal (mask u T) σ⟫ := by
  simp only [inputSignal, Signal.linear, inner_sum, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ T
  · simp [mask, hj]
  · simp [mask, hj, he j hj]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Only the open band needs a model array. The input mask need only
retain the directions that have nonzero inner product with this band. -/
theorem integral_bandCost_mask (o : Site) {r R : ℕ} (hr : r < R)
    (v : ↥D → E) (u : ↥U → E) (S : Finset ↥D) (T : Finset ↥U)
    (hS : ∀ x : ↥D, r < latticeRadius (x.val - o) → latticeRadius (x.val - o) < R → x ∈ S)
    (hT : ∀ x : ↥D, r < latticeRadius (x.val - o) → latticeRadius (x.val - o) < R →
      ∀ y ∉ T, ⟪v x, u y⟫ = 0) :
    (∫ g, bandCost D o r R g ∂arrayFieldLaw v u) =
      ∫ g, bandCost D o r R g ∂arrayFieldLaw (mask v S) (mask u T) := by
  rw [integral_arrayFieldLaw (integrable_bandCost o hr (arrayFieldLaw v u)),
    integral_arrayFieldLaw (integrable_bandCost o hr (arrayFieldLaw (mask v S) (mask u T)))]
  congr 1
  funext σ
  apply integral_congr_ae
  refine .of_forall fun z => bandCost_local o hr fun i hi hj => ?_
  rw [field_id, field_id, inner_add_right, inner_add_right,
    show mask v S i = v i from ite_eq_left (hS i hi hj), inner_inputSignal_mask (hT i hi hj)]

end UniqueCFT.Mixing
end
