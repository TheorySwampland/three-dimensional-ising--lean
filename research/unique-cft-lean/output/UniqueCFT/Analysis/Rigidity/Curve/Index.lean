module

public import UniqueCFT.Analysis.Rigidity.Curve.IndexSwap
public import UniqueCFT.Analysis.Rigidity.Curve.IndexQuery
public import UniqueCFT.Analysis.Rigidity.Curve.Jump

/-! The real Cauchy index changes under interchange of numerator and
denominator by the difference of the signs at the two ends. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType

theorem index_swap (p q : ℝ[X]) :
    index p q + index q p =
      (1-(-1:ℝ)^(p.natDegree+q.natDegree))*(sign p.leadingCoeff:ℝ)*(sign q.leadingCoeff:ℝ) :=
  index_swap_with jump_sum p q

end UniqueCFT.Rigidity.Curve
end
