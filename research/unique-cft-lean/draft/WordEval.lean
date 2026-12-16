import UniqueCFT.Entropy.WordTransfer
import UniqueCFT.Entropy.WordPhysical
import UniqueCFT.Conformal.Modular.Pulse

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H}

example [TopologicalSpace.SeparableSpace H] (hΩ : ‖Ω‖ = 1)
    (hf : FiniteChain Ω)
    (ha : ∀ k : ℕ, [NeZero k] → FiniteChain (put (0 : Fin k) Ω)) :
    Vacuum Ω :=
  Vacuum.of_sequence hΩ hf (sequenceTransfer_of_chain hΩ ha) (purifies hΩ) (modular Ω)

#print axioms exchange_limit
#print axioms channel_gain_le
#print axioms sequenceTransfer_of_chain
#print axioms purifies
#print axioms modular
#print axioms Vacuum.of_sequence
