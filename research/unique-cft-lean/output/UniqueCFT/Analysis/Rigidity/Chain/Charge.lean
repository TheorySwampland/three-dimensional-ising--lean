module

public import UniqueCFT.Analysis.Rigidity.Chain.Bound

/-! Total edge cost along a finite polygonal chain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

variable {E : Type*} [NormedAddCommGroup E]

def charge (v : E → ℝ) (σ : ℝ → ℝ) (p : ℕ → E) (n : ℕ) :=
  ∑ i ∈ Finset.range n, cost v σ (p i) (p (i+1))

end UniqueCFT.Rigidity.Chain
end
