module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! The test at the later of two independent uniform indices.
Repeated indices are retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

def paired {Ω : Type*} {m : ℕ} (X : Fin m → Ω → ℝ) : Ω → ℝ :=
  (((m : ℝ)^2)⁻¹) • ∑ i, ∑ j, X (max i j)

end UniqueCFT.Fusion
end
