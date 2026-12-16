module

public import UniqueCFT.Analysis.Rigidity.Gradient.Formal
public import UniqueCFT.Analysis.Rigidity.Gradient.Real
public import UniqueCFT.Analysis.Rigidity.Gradient

/-! The local gradient inequality in an arbitrary finite-dimensional
real normed space. No regularity of the zero set is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f v : E → ℝ}

theorem gradient_analytic (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    ∃ c θ : ℝ, 0 < c ∧ 1/2 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ x in 𝓝 (0:E), 0 < f x → c*(f x)^θ ≤ ‖fderiv ℝ f x‖ := by
  apply Arc.gradient_real (Module.finBasis ℝ E) ha hz
  apply Gradient.formal_gradient
  rw [Arc.scalar_zero,Function.comp_apply,map_zero,hz,Complex.ofReal_zero]

theorem Descent.of_analytic (hv : ∀ x, 0 ≤ v x) (hz : v 0 = 0)
    (ha : AnalyticAt ℝ (fun x => (v x)^2) 0) : Nonempty (Descent v) := by
  obtain ⟨c,θ,hc,hθ,ht,hg⟩ := gradient_analytic ha (by simp [hz])
  refine ⟨Descent.of_gradient hv hc hθ ht ?_⟩
  filter_upwards [ha.eventually_analyticAt,hg] with x hx hg' hp
  exact ⟨_,hx.differentiableAt.hasFDerivAt,hg' (sq_pos_of_pos hp)⟩

end UniqueCFT.Rigidity
end
