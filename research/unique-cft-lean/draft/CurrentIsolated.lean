import UniqueCFT.Lattice.Isolated.Charge
import UniqueCFT.Lattice.Isolated.Rate
import UniqueCFT.Conformal.WordVacuum

open UniqueCFT.Isolated

#print axioms controlled
#print axioms openLimit
#print axioms recover_exterior
#print axioms finite
#print axioms lower
#print axioms upper
#print axioms truncate_exterior
#print axioms frame_bound
#print axioms average_transfer
#print axioms transfer_of_tail
#print axioms tail_geometry
#print axioms stripRate_bdd
#print axioms exists_strip_bound
#print axioms smallTail_open
#print axioms UniqueCFT.Isolated.transfer
#print axioms transfer_same
#print axioms charge_le_liminf

open UniqueCFT.Entropy UniqueCFT.Entropy.Planar UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter Set

theorem actualVacuum (μ : FieldLaw) : PulseWord.Algebra.Vacuum (Planar.vacuum globalGerm μ.toMeasure) := by
  let := space_separable globalGerm μ.toMeasure
  exact PulseWord.Algebra.vacuum (norm_vacuum _ _)

theorem actualCharge {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    {X A₀ A B : Set ℂ} (hX : IsOpen X) (h₀ : IsOpen A₀) (hA : IsOpen A)
    (hne : A.Nonempty) (hB : IsOpen B) (hb : Bornology.IsBounded B)
    (hxi : X ⊆ A₀) (h0a : closure A₀ ⊆ A) (hab : A ⊆ B) :
    PulseWord.Algebra.chargeAt (Planar.vacuum globalGerm μ.toMeasure) (D.net B).commutant
      (D.net A).commutant (D.net X) ≤ deletionLimit ν N A₀ B X :=
  charge_le_liminf D hμ hN ha (actualVacuum μ) hX h₀ hA hne hB hb hxi h0a hab

#print axioms actualCharge

