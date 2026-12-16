module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! Finite vector charges carried by an ordered path. Atoms are
indexed separately from their positions, so merging several at
the same location requires no change to the path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def size (w : ι → ℝ) := (univ.filter fun i => w i ≠ 0).card

def net (v : ι → E) (w : ι → ℝ) := ∑ i, w i • v i

def flow (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (k : ℕ) :=
  ∑ i, if z i ≤ k then w i • v i else 0

def cost (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) :=
  ∑ k ∈ range n, d k * ‖flow z v w k‖

def move (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (a : ℕ) :=
  ∑ k ∈ range n, d k * ‖flow z v w k - (if a ≤ k then net v w else 0)‖

end UniqueCFT.Rigidity.Velocity.Circuit
end
