module

public import UniqueCFT.Entropy.WordApproximation
public import Mathlib.Algebra.Star.StarProjection

/-! Countable unital matrix units acting on a Hilbert space. Additional
commuting projections generate the abelian multiplicity algebra.
Generation is expressed by the commutant, so no norm-density assumption
on an algebra of coefficients enters the construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter
open scoped Topology

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Countable matrix units with a strongly convergent diagonal. -/
structure CountableUnits (S : VonNeumannAlgebra H) where
  e : ℕ → ℕ → Op H
  mem : ∀ i j, e i j ∈ S
  star_unit : ∀ i j, star (e i j) = e j i
  mul_unit : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  total : ∀ x : H, Tendsto (fun n => (∑ i ∈ Finset.range n, e i i) x) atTop (𝓝 x)

/-- Matrix units with a countably generated commuting multiplicity.
All the listed generators belong to S. -/
structure CountableMatrix (S : VonNeumannAlgebra H) extends CountableUnits S where
  p : ℕ → Op H
  p_mem : ∀ i, p i ∈ S
  proj : ∀ i, IsStarProjection (p i)
  commute : ∀ i j, Commute (p i) (p j)
  central : ∀ a i j, Commute (p a) (e i j)
  generated : ∀ x : Op H, (∀ i j, e i j * x = x * e i j) →
    (∀ a, p a * x = x * p a) → x ∈ S.commutant

end UniqueCFT.Entropy.Planar
end
