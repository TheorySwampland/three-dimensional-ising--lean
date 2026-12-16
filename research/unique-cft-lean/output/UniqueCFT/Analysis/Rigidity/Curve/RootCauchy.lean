module

public import UniqueCFT.Analysis.Rigidity.Curve.RootSearch
public import UniqueCFT.Analysis.Rigidity.Curve.IndexQuery

/-! A single signed sum over distinct real roots is half the index of
the logarithmic derivative multiplied by the polynomial weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p w : E → ℝ[X]}

theorem query_of_index (h : SignKnown (fun y => index (p y) (derivative (p y)*w y))) :
    SignKnown (fun y => ∑ x ∈ (p y).roots.toFinset, (sign ((w y).eval x) : ℝ)) := by
  obtain ⟨s,hs,ht⟩ := h
  refine ⟨s,hs,fun y z he => ?_⟩
  have hh := ht y z he
  dsimp only at hh ⊢
  rw [index_query,index_query] at hh
  exact mul_left_cancel₀ two_ne_zero hh

end UniqueCFT.Rigidity.Curve
end
