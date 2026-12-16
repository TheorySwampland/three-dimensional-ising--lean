module

public import UniqueCFT.Entropy.WordPure
import Mathlib.Tactic.Linarith

/-!
# Purification with an additional matrix factor

For finite commuting `F` and `P` only a single instance of the chain
identity is needed, at their full exterior. The relative commutant over
`P` is exact by its matrix units.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {Ω : H}

theorem Factor.rejoin (hf : Factor F) (hp : Apart P F) :
    join (cap P F) F = P.commutant := by
  rw [cap, commutant_join]
  exact hf.join_relative hp.symm

theorem Factor.purification_of_chain (hf : Factor F) (hΩ : ‖Ω‖ = 1)
    (hp : Factor P) (hpf : Apart P F)
    (he : mutualInfo Ω (join F P) (cap P F) = mutualInfo Ω F (cap P F) +
      mutualInfo Ω P (join (cap P F) F) - mutualInfo Ω P F) :
    mutualInfo Ω F P + mutualInfo Ω F (cap P F) = 2 * factorEntropy Ω F := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  rw [hf.rejoin hpf, hp.full_information hΩ, mutual_swap hΩ hpf] at he
  have e := (hf.join_factor hp hpf.symm).full_information hΩ
  rw [show (join F P).commutant = cap P F by rw [cap, join_comm F P]] at e
  linarith only [he, e, mutual_eq_entropy hΩ hf hp hpf.symm]

theorem Factor.purification_of_exterior (hf : Factor F) (hΩ : ‖Ω‖ = 1)
    (hp : Factor P) (hpf : Apart P F) (hd : Approximable (cap P F)) :
    mutualInfo Ω F P + mutualInfo Ω F (cap P F) = 2 * factorEntropy Ω F :=
  hf.purification_of_chain hΩ hp hpf (chain_approximable hΩ hf hp hd hpf.symm
    (cap_apart P F) (anti (le_join_left P F)))

theorem FiniteChain.purification_factor (h : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (hf : Factor F) (hp : Factor P) (hpf : Apart P F) :
    mutualInfo Ω F P + mutualInfo Ω F (cap P F) = 2 * factorEntropy Ω F :=
  hf.purification_of_chain hΩ hp hpf (h hf hp hpf.symm
    (cap_apart P F) (anti (le_join_left P F)))

end UniqueCFT.Entropy.PulseWord.Algebra
end
