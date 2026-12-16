module

public import UniqueCFT.Analysis.Rigidity.Newton.Pattern

/-! Comparison of a scalar family on a fixed interval with its
rescaling on a bounded angular interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

structure Window (f g : (E × ℝ) × ℝ → ℝ) (a : E) (p q k : ℕ) (M ρ : ℝ) : Prop where
  p_pos : 0 < p
  q_pos : 0 < q
  large : 1 ≤ M
  width : 0 < ρ
  bounds : ∃ A ≥ (1:ℝ), ∃ δ > (0:ℝ),
    ∀ y ∈ ball a δ, ∀ t ∈ Ioc (0:ℝ) δ, ∀ u : ℝ, |u| ≤ ρ →
      |f ((y,t^p),u)| ≤ A*(max |u| (t^q))^k ∧
      (M*t^q ≤ |u| → |u|^k ≤ A*|f ((y,t^p),u)|) ∧
      |f ((y,t^p),u)| = (t^q)^k * |g ((y,t),u/t^q)|

end UniqueCFT.Rigidity.Newton
end
