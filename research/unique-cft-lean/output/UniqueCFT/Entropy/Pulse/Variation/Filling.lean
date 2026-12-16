module

public import UniqueCFT.Entropy.Pulse.Cap
public import UniqueCFT.Entropy.WordTransport

/-! Relative closure on the commutant side propagates from the old
segment to the contracted one. The varying cut inside the plate is
identified by a relative commutant at both ends. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q T A A' : VonNeumannAlgebra H}

theorem split_new (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hj : join Q T = A) (ha : Apart Q T) (hs : A' ≤ A)
    (hc : Cyclic A.commutant Ω) (ht : Cyclic T Ω) (hx : (spatialGain Ω).test T)
    (hq : cap A.commutant T = Q) (hp : cap A'.commutant T = P)
    (hf : chargeAt Ω P Q T ≠ ⊤) (hi : T ≤ A') : join P T = A' := by
  have h₀ : ClosedOver A.commutant T :=
    closedOver_of_rejoin (anti (hi.trans hs)) ha
      (hj.trans (VonNeumannAlgebra.commutant_commutant _).symm)
  have h₁ := v.chain.transport v.dual hr (anti hs) (anti hi) hc ht hx h₀
    (show chargeAt Ω (cap A'.commutant T) (cap A.commutant T) T ≠ ⊤ by rwa [hp,hq])
  rw [← hp,h₁.rejoin,VonNeumannAlgebra.commutant_commutant]

end UniqueCFT.Entropy.Pulse.Variation
end
