module

public import UniqueCFT.Analysis.Rigidity.Slice
public import UniqueCFT.Selection.ChartResolution
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions

/-! A one-dimensional analytic center has a local alternative.
Either its residual vanishes identically and the hyperbolic
estimate applies, or the fixed point is isolated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Selection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {T U : E → E} {q : E}

def Isolated (D : Set E) (T : E → E) (q : E) : Prop :=
  ∀ᶠ y in 𝓝 q, y ∈ D → T y = y → y = q

theorem zeros_of_dim_one [FiniteDimensional ℝ E] (hr : Module.finrank ℝ E ≤ 1)
    {f : E → E} (h : AnalyticAt ℝ f 0) :
    (∀ᶠ x in 𝓝 (0:E), f x = 0) ∨ (∀ᶠ x in 𝓝 (0:E), f x = 0 → x = 0) := by
  by_cases hz : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hz
    exact Or.inl (.of_forall fun _ => Subsingleton.elim _ _)
  have he : Module.finrank ℝ ℝ = Module.finrank ℝ E := by rw [Module.finrank_self]; omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq he
  have hh : AnalyticAt ℝ (f ∘ e) 0 := h.comp_of_eq
    ((e : ℝ →L[ℝ] E).analyticAt 0) (map_zero _)
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.symm.continuous.tendsto 0
  rcases hh.eventually_eq_zero_or_eventually_ne_zero with hc|hc
  · left
    filter_upwards [ht.eventually hc] with x hx
    simpa only [Function.comp_apply,e.apply_symm_apply] using hx
  right
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hc)] with x hx heq
  by_contra hn
  have hne : e.symm x ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hn
  exact hx hne (by simpa only [Function.comp_apply,e.apply_symm_apply] using heq)

namespace Germ

variable [CompleteSpace E] (M : Germ T q)

theorem fixed_lift : ∀ᶠ y in 𝓝 q, T y = y →
    M.drift (M.coordinate y) = 0 ∧ M.lift (M.coordinate y) = y := by
  filter_upwards [M.chart_change] with y hy hf
  have he : M.change y = ↑(M.coordinate y) := by
    rw [change,hf,sub_self,map_zero,sub_self,sub_zero]
    rfl
  rw [he] at hy
  refine ⟨?_,hy⟩
  change M.component (M.chart ↑(M.coordinate y)) = 0
  rw [hy,component,hf,sub_self,map_zero]

theorem isolated_of_reduced (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y)
    (h : ∀ᶠ x in 𝓝 (0:M.Base), M.drift x = 0 → x = 0) : Isolated D U q := by
  filter_upwards [hu,M.fixed_lift,M.coordinate_limit.eventually h] with y hy hl he hm hf
  obtain ⟨hd,hh⟩ := hl ((hy hm).trans hf)
  rw [he hd,M.lift_zero] at hh
  exact hh.symm

theorem rank_one (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y)
    (hr : Module.finrank ℝ M.Base ≤ 1) (h : AnalyticAt ℝ M.drift 0) :
    EnergyAt D U q ∨ Isolated D U q := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  exact (zeros_of_dim_one hr h).imp (M.energy_of_trivial hu) (M.isolated_of_reduced hu)

end Germ
end UniqueCFT.Rigidity
end
