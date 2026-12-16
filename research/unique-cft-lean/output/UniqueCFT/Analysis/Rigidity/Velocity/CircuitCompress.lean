module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitInduct
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSplit

/-! Positive compression of balanced vector charges in arbitrary
finite dimension, with a uniform bound for the ordered cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

theorem compress (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Sparse E := by
  refine compress_of_cutting ?_ E
  intro X Y _ _ _ _ P L h N
  exact Circuit.split P L h N

end UniqueCFT.Rigidity.Velocity.Circuit
end
