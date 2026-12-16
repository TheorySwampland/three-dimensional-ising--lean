module

public import UniqueCFT.Analysis.Rigidity.Chain.Step
public import UniqueCFT.Analysis.Rigidity.Passage

/-! A simultaneous step on every sufficiently small scale together with a short passage to the zero set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def LocalStep (v : E → ℝ) : Prop :=
  ∀ r > (0:ℝ), ∃ S ∈ 𝓝 (0:E), S ⊆ closedBall (0:E) r ∧ IsCompact S ∧
    (∃ C > (0:ℝ), Step S v C) ∧ ∃ D > (0:ℝ), ∃ α ∈ Ioc (0:ℝ) 1, Passage S v D α

end UniqueCFT.Rigidity.Chain
end

