module

public import UniqueCFT.Entropy.Pulse.Cap

/-! Propagating relative commutant closure from a noncyclic base.
Strictness is used only for the larger algebra. In particular the
base may consist entirely of classical readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X : VonNeumannAlgebra H}

theorem ClosedOver.propagate (hp : ClosedOver P X) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω) (hi : P ≤ Q) (ha : Apart Q X)
    (hq : Cyclic Q Ω) (hx : Cyclic X Ω) (ht : (spatialGain Ω).test X)
    (hf : chargeAt Ω P Q X ≠ ⊤) : ClosedOver Q X := by
  have hz := v.chain.zero_of_closed v.dual hi ha ht hp
    (ne_top_of_le_ne_top hf (v.dual hi ha ht))
  have he := hr.strict (le_cap_cap ha) (cap_apart _ _) hq hx ht hz
  exact (cap_cap Q X).symm.trans he

end UniqueCFT.Entropy.PulseWord.Algebra
end
