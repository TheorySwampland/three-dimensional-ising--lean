module

public import StressTensor.IsingIII.RealTime.Schur.Wedge

/-! Compression in a single magnetic wedge and simultaneous lifting
in all spatial wedges containing a prescribed compact set. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Wedge

open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open RealTime.Schur (region)

variable (R : WightmanFamily 2) (P : GNS.space R →L[ℂ] GNS.space R)

/-- The lift acts by the prescribed compression on the whole projected
subspace and reduces its orthogonal complement. -/
def Compresses : Prop :=
  ∀ e b, ∀ A ∈ Edge.localAlg R (region e b),
    ∃ B ∈ Edge.localAlg R (region e b), ‖B‖ ≤ ‖A‖ ∧ B * P = P * B ∧
      ∀ x, B (P x) = P (A (P x))

/-- One lift of a bounded operator works in all wedges containing K,
even when K has several components. -/
def Lifts : Prop :=
  ∀ (A : GNS.space R →L[ℂ] GNS.space R) (K : Set (Point 2)), IsCompact K →
    (∀ e b, K ⊆ region e b → A ∈ Edge.localAlg R (region e b)) →
    ∃ B : GNS.space R →L[ℂ] GNS.space R, ‖B‖ ≤ ‖A‖ ∧ B * P = P * B ∧
      (∀ x, B (P x) = P (A (P x))) ∧
      ∀ e b, K ⊆ region e b → B ∈ Edge.localAlg R (region e b)

end StressTensor.IsingIII.Generation.Wedge
end
