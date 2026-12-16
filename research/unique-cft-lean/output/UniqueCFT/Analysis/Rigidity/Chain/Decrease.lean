module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! First variation at positive residuals. The cap absorbs vertical
work at the two free ends of the chain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Decrease (S : Set E) (β ε : ℝ) (v : E → ℝ) (ω : Form E) (U : E → E) (K : ℝ) : Prop where
  stays : ∀ x ∈ S, 0 < v x → ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • U x ∈ S
  endCost : ∀ x ∈ S, 0 < v x → ∃ a : ℝ,
    HasDerivAt (fun t : ℝ => cap β v (x - t • U x)) a 0 ∧ a < -|ω x (U x)|
  edgeCost : ∀ x ∈ S, ∀ y ∈ S, short v 1 x y → ∃ a : ℝ,
    HasDerivAt (fun t : ℝ => fee β ε v (x - t • U x) (y - t • U y)) a 0 ∧
    a ≤ -(K*(v x+v y)*‖y-x‖)
  workCost : ∀ x ∈ S, ∀ y ∈ S, short v 1 x y → ∃ a : ℝ,
    HasDerivAt (fun t : ℝ => edge ω (x - t • U x) (y - t • U y)) a 0 ∧
    |a - ω x (U x) + ω y (U y)| ≤ K*(v x+v y)*‖y-x‖

end UniqueCFT.Rigidity.Chain.Tariff
end
