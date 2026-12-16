module

public import UniqueCFT.Entropy.Curve.Conserve
public import UniqueCFT.Entropy.Curve.Pin

/-! A common record is read in the spin basis. The first endpoint
keeps its full matrix algebra. At the other endpoint one may either
keep the full algebra or read the spin basis as a second record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure CommonTransfer (S : Finset Site → Finset Site → ℝ) (N : ℕ → ℝ)
    (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H) (P A Y : Set ℂ) : Prop where
  quantum : Converges (fun n => pinReading S (N n) P ∅ A Y)
    (chargeAt Ω (D P) (join (D P) (M Y)) (M A))
  classical : Converges (fun n => readReading S (N n) P A Y)
    (chargeAt Ω (D P) (join (D P) (D Y)) (M A))

end UniqueCFT.Entropy.Sweep.Curve
end
