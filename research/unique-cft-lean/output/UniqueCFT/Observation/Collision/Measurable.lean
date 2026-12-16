module

public import UniqueCFT.Observation.Collision.Cancellation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Measurable supports of the finite geometric cover, including ties. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory

private theorem pred_all {Z I : Type*} [MeasurableSpace Z] [Countable I]
    {P : Z → I → Prop} (h : ∀ i, MeasurableSet {z | P z i}) :
    MeasurableSet {z | ∀ i, P z i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem pred_and {Z : Type*} [MeasurableSpace Z] {P Q : Z → Prop}
    (h : MeasurableSet {z | P z}) (h' : MeasurableSet {z | Q z}) :
    MeasurableSet {z | P z ∧ Q z} := h.inter h'

private theorem pred_not {Z : Type*} [MeasurableSpace Z] {P : Z → Prop}
    (h : MeasurableSet {z | P z}) : MeasurableSet {z | ¬P z} := h.compl

local macro "distance_set" : tactic => `(tactic|
  repeat' first
    | exact MeasurableSet.const _
    | apply pred_and
    | apply pred_not
    | apply MeasurableSet.imp
    | (apply pred_all; intro)
    | exact measurableSet_lt (by fun_prop) (by fun_prop)
    | exact measurableSet_le (by fun_prop) (by fun_prop))

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {n N : ℕ}

theorem measurable_separated (ε : ℝ) :
    MeasurableSet {x : Fin n → X | Separated ε x} := by
  unfold Separated
  distance_set

namespace Geometry

variable (g : Geometry) (i j k q : Fin n)

theorem measurable_isolated :
    MeasurableSet {x : Fin n → X | g.isolated x i j} := by
  unfold isolated small
  distance_set

theorem measurable_cluster :
    MeasurableSet {x : Fin n → X | g.cluster x i j k} := by
  unfold cluster small Nearest Third
  distance_set

theorem measurable_crowded :
    MeasurableSet {x : Fin n → X | g.crowded x i j k q} := by
  unfold crowded Fourth span
  distance_set

theorem measurable_legal (b : Branch N) :
    MeasurableSet {x : Fin n → X | g.legal x i j k q b} := by
  cases b <;> simp only [legal, alone, small, outerPair, outerTriple, Fourth, span, Regime.bin]
  all_goals
    repeat' first
      | exact g.measurable_cluster _ _ _
      | exact g.measurable_isolated _ _
      | exact g.measurable_crowded _ _ _ _
      | exact MeasurableSet.const _
      | apply pred_and
      | apply pred_not
      | apply MeasurableSet.imp
      | (apply pred_all; intro)
      | exact measurableSet_lt (by fun_prop) (by fun_prop)
      | exact measurableSet_le (by fun_prop) (by fun_prop)

end Geometry
end UniqueCFT.Observation.Collision
end
