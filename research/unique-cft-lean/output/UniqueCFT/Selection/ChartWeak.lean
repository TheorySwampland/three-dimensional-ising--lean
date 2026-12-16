module

public import UniqueCFT.Selection.ChartSubspace
public import UniqueCFT.Selection.ChartGerm
public import UniqueCFT.Analysis.Rigidity.Chain.WeakNear

/-! A primitive at the base point gives energy on the full chart.
In particular it suffices on every non-isolated family through that
point, without a bound on the dimension of the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter Set Selection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T U : E → E} {D : Set E} {q : E} (M : Germ T q)
    {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}

theorem weak_energy (hb : Relative G M.drift) (ht : AnalyticAt ℝ T q)
    (hw : Chain.WeakLocal M.drift (paired G M.drift))
    (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y) : EnergyAt D U q := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  obtain ⟨H⟩ := hb.hasCenter_of_weak (M.analytic_drift ht) hw
  exact M.energy H hu

theorem weak_control_of_local (hb : Relative G M.drift) (ht : AnalyticAt ℝ T q)
    (hw : Chain.WeakLocal M.drift (paired G M.drift)) : M.Control := by
  intro _ hq _ _ D
  have he : EnergyAt D T q := M.weak_energy hb ht hw (.of_forall fun _ _ => rfl)
  exact frequently_nhds_iff.mpr fun _ h _ => ⟨q,h,hq,he⟩

end UniqueCFT.Rigidity.Germ
end
