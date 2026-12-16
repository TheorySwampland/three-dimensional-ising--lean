module

public import UniqueCFT.Entropy.Curve.CopyChain
public import UniqueCFT.Conformal.FiniteChain.Result

/-! Apply the finite-factor chain rule on every finite direct sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

theorem matrixChains (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : MatrixChains H := by
  intro n _ v h
  exact finiteChain h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E P F : VonNeumannAlgebra H} {Ω : H}

theorem FiniteRecord.chain (hE : FiniteRecord E) (hΩ : ‖Ω‖ = 1) (hF : Factor F)
    (hf : Apart F E) (hg : Apart (join E F) P) :
    mutualInfo Ω (join E F) P =
      mutualInfo Ω E P + mutualInfo Ω F (join P E) - mutualInfo Ω F E :=
  record_chain (matrixChains H) hΩ hF hE hf hg

theorem FiniteRecord.chain_swap (hE : FiniteRecord E) (hΩ : ‖Ω‖ = 1) (hF : Factor F)
    (hf : Apart F E) (hg : Apart (join E F) P) :
    mutualInfo Ω (join E F) P =
      mutualInfo Ω F P + mutualInfo Ω E (join P F) - mutualInfo Ω E F :=
  record_chain_swap (matrixChains H) hΩ hF hE hf hg

end UniqueCFT.Entropy.PulseWord.Algebra
end
