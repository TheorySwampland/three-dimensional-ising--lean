module

public import UniqueCFT.Lattice.Observation.Contract

/-!
Commutation of a Gaussian field update with a remote terminal contraction.
This identifies the same random field under different decompositions into
exterior and interior records.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory Mixing Erasure

variable {B E : Type*} {V : Type} [Fintype V] [DecidableEq V]
    {S U : Finset V} {H : B → V → ℝ}

theorem measurable_contractField [MeasurableSpace B]
    (mH : ∀ i, Measurable fun b => H b i) (U : Finset V) (j : Option V) :
    Measurable (fun b => contractField U (H b) j) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hi : j = contractVertex U i
  · simpa only [ite_eq_left hi] using mH i
  · simp only [ite_eq_right hi]
    exact measurable_const

theorem contractField_add (U : Finset V) (g h : V → ℝ) :
    contractField U (g + h) = contractField U g + contractField U h := by
  funext i
  cases i with
  | none => simp only [Pi.add_apply, contractField_none, Finset.sum_add_distrib]
  | some i =>
    simp only [Pi.add_apply, contractField_some]
    split <;> simp

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype V] [DecidableEq V] in
theorem field_outside (w : ↥S → E) (z : E) {i : V} (hi : i ∉ S) :
    field (Subtype.val : ↥S → V) w z i = 0 := by
  rw [Overlap.field_subtype, Overlap.extendDirection, dite_eq_right hi, inner_zero_left]

theorem contractField_local (hSU : Disjoint S U) (w : ↥S → E) (z : E) :
    contractField U (field (Subtype.val : ↥S → V) w z) =
      field (some ∘ (Subtype.val : ↥S → V)) w z := by
  funext y
  cases y with
  | none =>
    rw [contractField_none]
    refine Eq.trans (Finset.sum_eq_zero fun i hi => field_outside w z
      (fun h => Finset.disjoint_left.mp hSU h hi)) ?_
    simp [field]
  | some i =>
    have he : field (some ∘ (Subtype.val : ↥S → V)) w z (some i) =
        field (Subtype.val : ↥S → V) w z i := field_embed Function.Embedding.some _ _ _ _
    rw [contractField_some, he]
    by_cases hi : i ∈ U
    · rw [ite_eq_left hi, field_outside w z (fun h => Finset.disjoint_left.mp hSU h hi)]
    · exact ite_eq_right hi

theorem updated_contract (H : B → V → ℝ) (hSU : Disjoint S U) (w : ↥S → E) :
    updated (fun b => contractField U (H b)) (some ∘ (Subtype.val : ↥S → V)) w =
      contractField U ∘ updated H (Subtype.val : ↥S → V) w := by
  funext z
  rw [updated, Function.comp_apply, updated, contractField_add, contractField_local hSU]

/-- Push forward the uncontracted law to a single common field space. -/
theorem map_updated_contract [MeasurableSpace B] [MeasurableSpace E] [BorelSpace E]
    (mH : ∀ i, Measurable fun b => H b i) (hSU : Disjoint S U) (w : ↥S → E)
    (μ : Measure (B × E)) :
    (μ.map (updated H (Subtype.val : ↥S → V) w)).map (contractField U) =
      μ.map (updated (fun b => contractField U (H b)) (some ∘ (Subtype.val : ↥S → V)) w) := by
  rw [updated_contract _ hSU]
  exact Measure.map_map
    (Measurable.of_eval (measurable_contractField (H := id) (fun i => measurable_pi_apply i) U))
    (Measurable.of_eval (measurable_updated mH _ _))

end UniqueCFT.Observation.Gibbs
end
