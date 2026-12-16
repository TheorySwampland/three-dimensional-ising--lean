module

public import UniqueCFT.Analysis.Rigidity.Chain.RadiusPrimitive
public import UniqueCFT.Analysis.Rigidity.Chain.MinimizeCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Each free end pays a power of its residual. The extra edge charge
vanishes to first order in the length and permits a cut on any edge
whose length is comparable to the residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cap (β : ℝ) (v : E → ℝ) (x : E) := v x ^ (1+β)

def fee (β ε : ℝ) (v : E → ℝ) (x y : E) :=
  ε * (v x + v y + (v x + v y) ^ (β/4) * ‖y-x‖ ^ (β/4)) * ‖y-x‖

def profit (β ε : ℝ) (v : E → ℝ) (ω : Form E) (p : ℕ → E) (n : ℕ) :=
  |work ω p n| - expense (fee β ε v) p n - cap β v (p 0) - cap β v (p n)

def short (v : E → ℝ) (c : ℝ) (x y : E) :=
  0 < v x ∧ 0 < v y ∧ ‖y-x‖ ≤ c * min (v x) (v y)

def slope (v : E → ℝ) (x : E) := -Real.log ((v x)^2)

end UniqueCFT.Rigidity.Chain.Tariff
end
