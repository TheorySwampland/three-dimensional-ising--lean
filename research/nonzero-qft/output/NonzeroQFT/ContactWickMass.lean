module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic

/-! Total mass and two kinds of collision mass for a finite two-point kernel. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

variable {V : Type*} [Fintype V]

/-- Total mass of a finite two-point kernel. -/
def pairMass (q : V → V → ℝ) : ℝ := ∑ x, ∑ y, q x y

open scoped Classical in
/-- Collision mass of the two ends of a single pair. -/
def samePairMass (q : V → V → ℝ) (near : V → V → Prop) : ℝ :=
  ∑ x, ∑ y, if near x y then q x y else 0

open scoped Classical in
/-- Collision mass of two independent first coordinates after summing their partners. -/
def crossPairMass (q : V → V → ℝ) (near : V → V → Prop) : ℝ :=
  ∑ x, ∑ u, if near x u then (∑ y, q x y) * (∑ v, q u v) else 0

/-- At least two distinct insertion labels have nearby values. -/
def hasNearPair {I : Type*} (near : V → V → Prop) (z : I → V) : Prop :=
  ∃ i j, i ≠ j ∧ near (z i) (z j)

end NonzeroQFT
end
