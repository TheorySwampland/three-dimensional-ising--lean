module

public import UniqueCFT.Entropy.FiniteChain.Score

/-! The relative entropy identity needed for the finite-side chain.
Only matrix averages in a fixed ambient algebra occur. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Set MeasureTheory FiniteChain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def RelativeChain (Ω : H) : Prop :=
  ∀ {A B N : VonNeumannAlgebra H} {m n : ℕ} (e : Chart A m) (f : Chart B n),
    m ≠ 0 → n ≠ 0 → A ≤ N → B ≤ N → Apart A B →
    let ρ := expect Ω
    let σ := f.average ρ
    let τ := e.average σ
    IntegrableOn (Kosaki.integrand (score N ρ σ)) (Ioi 0) →
    IntegrableOn (Kosaki.integrand (score N σ τ)) (Ioi 0) →
    IntegrableOn (Kosaki.integrand (score N ρ τ)) (Ioi 0) →
    relative N ρ τ = relative N ρ σ + relative N σ τ

end UniqueCFT.Entropy.PulseWord.Algebra
end
