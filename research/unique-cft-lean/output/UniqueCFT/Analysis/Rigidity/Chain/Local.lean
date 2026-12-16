module

public import UniqueCFT.Analysis.Rigidity.Chain.Fill
public import UniqueCFT.Analysis.Rigidity.Passage

/-! Local geometric hypotheses for the finite chain construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Local (v : E → ℝ) : Prop :=
  ∀ r > (0:ℝ), ∃ S ∈ 𝓝 (0:E), S ⊆ closedBall (0:E) r ∧
    (∃ C ≥ (0:ℝ), Fills S v C) ∧ ∃ D > (0:ℝ), ∃ α ∈ Ioc (0:ℝ) 1, Passage S v D α

end UniqueCFT.Rigidity.Chain
end
