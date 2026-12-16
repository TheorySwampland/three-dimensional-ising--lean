module

public import UniqueCFT.Entropy.Isolated.Bound
public import UniqueCFT.Entropy.Contact.Transfer

/-! The isolated-cut estimate is unchanged by unitary identification
on open sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Planar Pulse PulseWord.Algebra Geometry.Pulse

variable {g : ℝ → ℝ} {r : ℝ}

theorem BoundAt.transport {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Ω : H} {Ω' : K} {M : Set ℂ → VonNeumannAlgebra H} {N : Set ℂ → VonNeumannAlgebra K}
    (h : BoundAt Ω M g r) (e : H ≃ₗᵢ[ℂ] K) (hΩ : ‖Ω‖ = 1) (he : e Ω = Ω')
    (hN : ∀ U, IsOpen U → N U = represent e (M U)) : BoundAt Ω' N g r := by
  intro L m d hm hl hd hr hs
  rw [← he, hN _ (open_above _), hN _ (open_capWindow _ _), hN _ (open_shallowWindow _ _ _),
    represent_commutant, represent_commutant, chargeAt_represent e hΩ]
  exact h hm hl hd hr hs

end UniqueCFT.Entropy.Isolated

end
