module

public import NonGaussianQFT.Current.Trial

/-! Summation over source labels with a common nonnegative test.
The order of the labels is retained, even at coincident vertices. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def bilinearSum (S : Finset V) (f : V → ℝ) (F : V → V → ℝ) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, f a * f b * F a b

def quartetSum (S : Finset V) (f : V → ℝ) (F : V → V → V → V → ℝ) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, f a * f b * f c * f d * F a b c d

namespace Graph

variable (g : Graph V E)

/-- A row of the unnormalized two-point kernel against the source test. -/
def potential (D S : Finset V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ a ∈ S, f a * g.Z D (pair a x)

/-- Total weight, with the event that the first color meets the other trial. -/
def totalHit (D S : Finset V) (f : V → ℝ) : ℝ :=
  quartetSum S f (g.hitMass D)

def weightedHit (D S : Finset V) (f w : V → ℝ) : ℝ :=
  ∑ x ∈ S, w x * quartetSum S f (fun a b c d => g.hitAt D a b c d x)

def visitMoment (D S : Finset V) (f w : V → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, w x * w y *
    bilinearSum S f (fun a b => g.visitTwo D a b x y) ^ 2

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
