module

public import UniqueCFT.Analysis.Rigidity.Chain.Bound

/-! A uniform modulus for small chords. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter
open scoped Topology

structure Modulus (σ : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ σ x
  mono : Monotone σ
  tendsto : Tendsto σ (𝓝 0) (𝓝 0)

end UniqueCFT.Rigidity.Chain
end
