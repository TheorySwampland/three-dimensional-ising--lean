module

public import UniqueCFT.Conformal.Domain.Group
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Identification of a graph limit of ordinary unitary generators.
Uniform control on every time follows directly from unitarity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem tendsto_skew (U : OneParameterUnitaryGroup E) {x y : ℕ → E} {ξ η : E}
    (hx : Tendsto x atTop (𝓝 ξ)) (hy : CauchySeq y)
    (hd : ∀ n, HasDerivAt (fun t => U.U t (x n)) (y n) 0)
    (hξ : HasDerivAt (fun t => U.U t ξ) η 0) : Tendsto y atTop (𝓝 η) := by
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hy
  have hu : TendstoUniformly (fun n t => U.U t (y n)) (fun t => U.U t z) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n hn
    intro t
    rw [dist_eq_norm, ← map_sub, Domain.norm_orbit, ← dist_eq_norm, dist_comm]
    exact hn
  have ha (n : ℕ) (s : ℝ) : HasDerivAt (fun t => U.U t (x n)) (U.U s (y n)) s := by
    have hn := Domain.mem_generatorDomain_of_hasDerivAt U (hd n)
    rw [(hd n).unique (Domain.hasDerivAt_energy U hn), map_smul]
    exact Domain.hasDerivAt_energy_at U hn s
  have hd' := hasDerivAt_of_tendstoUniformly (f := fun n t => U.U t (x n))
    (g := fun t => U.U t ξ) hu (Eventually.of_forall ha)
    (fun t => ((U.U t).continuous.tendsto ξ).comp hx) 0
  rw [U.zero, one_apply_eq_self] at hd'
  rwa [hξ.unique hd']

end UniqueCFT.Diamond
end
