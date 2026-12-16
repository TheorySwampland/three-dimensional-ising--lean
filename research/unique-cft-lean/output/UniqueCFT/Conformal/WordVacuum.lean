module

public import UniqueCFT.Conformal.FiniteChain.Result
public import UniqueCFT.Conformal.Modular.Pulse
public import UniqueCFT.Entropy.WordPhysical
public import UniqueCFT.Entropy.WordTransfer

/-!
# The concrete vacuum information laws

For an arbitrary unit vector the matrix chain rule, exchange construction,
purification identity and modular conjugation now supply all analytic
inputs to the pulse argument. Separability is used for diagonal recovery
on a join of two independently varying matrix approximations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H}

theorem sequenceTransfer (hΩ : ‖Ω‖ = 1) : SequenceTransfer Ω :=
  sequenceTransfer_of_chain hΩ fun _ _ => finiteChain (by rw [put_norm, hΩ])

theorem vacuum [TopologicalSpace.SeparableSpace H] (hΩ : ‖Ω‖ = 1) : Vacuum Ω :=
  Vacuum.of_sequence hΩ (finiteChain hΩ) (sequenceTransfer hΩ) (purifies hΩ) (modular Ω)

end UniqueCFT.Entropy.PulseWord.Algebra
end
