module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectLevel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Prefix data at a fixed outer radius. The initial velocity
has the first slope, and each correction uses the radius before
the next contraction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slopeAt (q R : ℝ) (i : ℕ) := -Real.log (q^(i-1)*R)

def lowerAt (N : ℕ) (q R δ : ℝ) (i : ℕ) :=
  (1/2:ℝ) - ∑ j ∈ Finset.range i, charge N (slopeAt q R (j+1)) δ

structure Tower (S : Set E) (N : ℕ) (q R δ : ℝ) (U : ℕ → E → E) (n : ℕ) : Prop where
  start : ∀ x ∈ S, U 0 x = (-Real.log R) • x
  move : ∀ i < n, ∀ x ∈ S, ‖U (i+1) x-U i x‖ ≤ 2*(δ*(q^i*R))
  incr : ∀ i ≤ n, ∀ x ∈ S, ∀ y ∈ S,
    Increment (slopeAt q R i) (lowerAt N q R δ i) x y (U i x) (U i y)

end UniqueCFT.Rigidity.Velocity.Pass
end
