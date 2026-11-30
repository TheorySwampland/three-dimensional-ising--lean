module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Analytic continuation of membership in a closed complex subspace. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A holomorphic curve taking values in a closed subspace on a set accumulating at an
interior point takes values in the subspace throughout the connected domain. -/
theorem mapsTo_submodule_of_frequently_mem (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    {f : ℂ → E} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h : ∃ᶠ z in 𝓝[≠] z₀, f z ∈ S) : MapsTo f U S := by
  have hq : AnalyticOnNhd ℂ (S.mkQL ∘ f) U :=
    fun z hz => (S.mkQL.analyticAt _).comp (hf z hz)
  have hzero := hq.eqOn_zero_of_preconnected_of_frequently_eq_zero hU hz₀
    (h.mono fun z hz => (Submodule.Quotient.mk_eq_zero S).2 hz)
  exact fun z hz => (Submodule.Quotient.mk_eq_zero S).1 (hzero hz)

/-- Real parameters accumulating at a point of the domain suffice for continuation
of closed-subspace membership along a holomorphic curve. -/
theorem mapsTo_submodule_of_frequently_mem_real (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    {f : ℂ → E} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    {x : ℝ} (hx : (x : ℂ) ∈ U) (h : ∃ᶠ t : ℝ in 𝓝[≠] x, f t ∈ S) : MapsTo f U S := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => by simpa using ht
  exact mapsTo_submodule_of_frequently_mem S hS hf hU hx (ht.frequently h)

end NonzeroQFT
