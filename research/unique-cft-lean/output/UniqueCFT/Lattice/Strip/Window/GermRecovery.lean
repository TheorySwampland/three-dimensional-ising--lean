module

public import UniqueCFT.Lattice.Strip.Window.GermOrder
public import UniqueCFT.Entropy.Kosaki.GermSup
import Mathlib.Tactic.Linarith

/-! The recoverable vectors form a closed linear space. Thus recovery on
an increasing exhaustion uses only the eventual inclusion of the bounded
observations, without an upper locality assertion on the full volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Submodule MeasureTheory
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E}
    {U V : ℕ → Submodule ℝ H}
    [∀ n, (U n).HasOrthogonalProjection] [∀ n, (V n).HasOrthogonalProjection]

def recoverable (J : E →ₗᵢ[ℝ] H) (U : ℕ → Submodule ℝ H)
    [∀ n, (U n).HasOrthogonalProjection] : Submodule ℝ E where
  carrier := {x | Tendsto (fun n => (U n).starProjection (J x)) atTop (𝓝 (J x))}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
    exact hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢
    exact hx.const_smul c

theorem recoverable_closed (J : E →ₗᵢ[ℝ] H) (U : ℕ → Submodule ℝ H)
    [∀ n, (U n).HasOrthogonalProjection] : IsClosed (recoverable J U : Set E) := by
  apply isClosed_of_closure_subset
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by positivity)
  have ht : Tendsto (fun n => (U n).starProjection (J y)) atTop (𝓝 (J y)) := hy
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / 3) (by positivity)] with n hn
  have hd := projection_dist_le (U n) (J x) (J y)
  have he : dist (J x) (J y) < ε / 3 := by rw [J.dist_map]; exact hxy
  refine (dist_triangle4 _ ((U n).starProjection (J y)) (J y) _).trans_lt ?_
  rw [dist_comm (J y) (J x)]
  linarith only [hd, he, hn]

theorem GermRecovery.enlarge (h : GermRecovery J P U) (hUV : ∀ᶠ n in atTop, U n ≤ V n) :
    GermRecovery J P V := by
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hUV, Metric.tendsto_nhds.mp (h x hx) ε hε] with n hn ht
  exact (projection_best _ (hn ((U n).starProjection_apply_mem (J x)))).trans_lt ht

theorem GermRecovery.closed_span {ι : Type*} {B : ι → Submodule ℝ E}
    (h : ∀ i, GermRecovery J (B i) U) :
    GermRecovery J (⨆ i, B i).topologicalClosure U :=
  show (⨆ i, B i).topologicalClosure ≤ recoverable J U from
    Submodule.topologicalClosure_minimal _ (iSup_le fun i => show B i ≤ recoverable J U from
      fun _ hx => h i _ hx) (recoverable_closed J U)

theorem GermRecovery.sigma {Ξ : Type*} [m₀ : MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsFiniteMeasure ρ] {m : ℕ → MeasurableSpace Ξ} {L : Lp ℝ 2 ρ →ₗᵢ[ℝ] H}
    (hm : ∀ k, m k ≤ m₀) (hmono : Monotone m)
    (h : ∀ k, GermRecovery L (lpMeas ℝ ℝ (m k) 2 ρ) U) :
    GermRecovery L (lpMeas ℝ ℝ (⨆ k, m k) 2 ρ) U := by
  rw [lpMeas_iSup ρ hm hmono]
  exact GermRecovery.closed_span h

end UniqueCFT.Entropy.Kosaki
end
