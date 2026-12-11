module

public import NonGaussianQFT.Current.Basic

/-! The two-current experiment rooted at a labelled source.
All sums are unnormalized, including in sectors of zero mass. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Graph

variable (g : Graph V E)

/-- The component in both colors, starting at the first endpoint. -/
def root (a : V) (n m : State E) : Finset V :=
  g.cluster (occupied n ∪ occupied m) a

/-- Mass of the event that two specified sites lie in the complete component. -/
def visitTwo (D : Finset V) (a b x y : V) : ℝ :=
  g.two D (pair a b) 0 (fun n m =>
    if x ∈ g.root a n m ∧ y ∈ g.root a n m then 1 else 0)

/-- Both source pairs are connected in the union of two sourced currents. -/
def joinedMass (D : Finset V) (a b c d : V) : ℝ :=
  g.two D (pair a b) (pair c d) (fun n m =>
    if c ∈ g.root a n m then 1 else 0)

/-- Two trials, each consisting of one sourced current and one vacuum current. -/
def trials (D : Finset V) (a b c d : V)
    (F : State E → State E → State E → State E → ℝ) : ℝ :=
  g.two D (pair a b) 0 fun n m => g.two D (pair c d) 0 (F n m)

/-- Only the first color of the first trial is used to detect the intersection. -/
def Hit (a c : V) (n r s : State E) : Prop :=
  ¬Disjoint (g.cluster (occupied n) a) (g.root c r s)

def hitMass (D : Finset V) (a b c d : V) : ℝ :=
  g.trials D a b c d fun n _ r s => if g.Hit a c n r s then 1 else 0

/-- A hit with an additional common visit by the two complete components. -/
def hitAt (D : Finset V) (a b c d x : V) : ℝ :=
  g.trials D a b c d fun n m r s =>
    if g.Hit a c n r s ∧ x ∈ g.root a n m ∧ x ∈ g.root c r s then 1 else 0

/-- Four-spin quantity without the normalization by the partition function. -/
def deficit (D : Finset V) (a b c d : V) : ℝ :=
  g.Z D (pair a b) * g.Z D (pair c d) + g.Z D (pair a c) * g.Z D (pair b d) +
  g.Z D (pair a d) * g.Z D (pair b c) - g.Z D (pair a b + pair c d) * g.Z D 0

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
