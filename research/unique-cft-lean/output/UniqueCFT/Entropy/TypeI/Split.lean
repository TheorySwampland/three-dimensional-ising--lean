module

public import UniqueCFT.Entropy.TypeI.Coefficient
public import UniqueCFT.Entropy.WordAlgebra

/-!
# A split inclusion and recovery by testing its middle algebra

The intermediate type I algebra is specified as the commutant of a
complete system of matrix units. Coefficients of a joint operator land
in its inner algebra by a double commutant argument. This gives the
slicing step without imposing any finite-dimensionality on either side.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open PulseWord.Algebra

variable {P Q B T : VonNeumannAlgebra H}

/-- A type I algebra between P and Q, described by matrix units on its
commuting side. The Hilbert space is allowed to be infinite-dimensional. -/
structure Split (P Q : VonNeumannAlgebra H) where
  Index : Type
  units : Units H Index
  inner : ∀ a ∈ P, units.Invariant a
  outer : ∀ a, units.Invariant a → a ∈ Q

namespace Split

variable (s : Split P Q) {a : H →L[ℂ] H}

theorem coefficient_commutant (hb : B ≤ P) (ha : a ∈ B.commutant) (i j : s.Index) :
    s.units.coefficient a i j ∈ B.commutant :=
  VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hx =>
    s.units.commute_coefficient (s.inner _ (hb hx))
      (VonNeumannAlgebra.mem_commutant_iff.mp ha _ hx) i j

theorem coefficient_mem (hb : B ≤ P) (ha : a ∈ join B Q.commutant) (i j : s.Index) :
    s.units.coefficient a i j ∈ B := by
  rw [← B.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro z hz
  apply Eq.symm
  apply s.units.commute_of_coefficient (s.units.invariant _ _ _)
  intro k l
  have hu := s.units.invariant z k l
  have he : s.units.coefficient z k l ∈ Q.commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact s.outer _ hu
  have h : Commute (s.units.coefficient z k l) a :=
    VonNeumannAlgebra.mem_commutant_iff.mp
      (show a ∈ (meet B.commutant Q.commutant.commutant).commutant from ha)
      _ ⟨s.coefficient_commutant hb hz k l,he⟩
  exact (s.units.commute_coefficient hu h i j).symm

include s in
/-- An annular commutant inclusion localizes every repeated coefficient
to B. To recover P inside T it suffices to test operators in B against
the common part of P and T. -/
theorem recover (hb : B ≤ P) (ht : T.commutant ≤ join B Q.commutant)
    (he : meet B (meet P T).commutant ≤ P.commutant) : P ≤ T := by
  rw [← T.commutant_commutant]
  apply Apart.symm
  intro a ha
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb'
  apply s.units.commute_of_coefficient (s.inner _ hb')
  intro i j
  have hc : s.units.coefficient a i j ∈ (meet P T).commutant :=
    s.coefficient_commutant (le_meet.mp le_rfl).1
      (anti (le_meet.mp le_rfl).2 ha) i j
  exact VonNeumannAlgebra.mem_commutant_iff.mp
    (he ⟨s.coefficient_mem hb (ht ha) i j,hc⟩) b hb'

end Split
end UniqueCFT.Entropy.TypeI
end
