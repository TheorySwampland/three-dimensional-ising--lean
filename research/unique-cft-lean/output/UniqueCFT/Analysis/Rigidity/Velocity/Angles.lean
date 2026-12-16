module

public import UniqueCFT.Analysis.Rigidity.Velocity.AngularFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Every pair in a fixed finite sample admits a simultaneous
positive velocity whose transverse component is arbitrarily small.
No lower bound on the separation of the points is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter Metric
open scoped Topology RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {F : E → ℝ} {ε : ℝ}

theorem directions_mem (p : ι → E) :
    directions p ∈ closedBall (0:ι × ι → E) 1 := by
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  unfold directions
  by_cases he : chord p a = 0
  · simp [he]
  exact (NormedSpace.norm_normalize he).le

variable [FiniteDimensional ℝ E]

theorem angles (hs : Simultaneous (ι → E))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ p in 𝓝 (0:ι → E), ∃ V : ι → E,
      (∀ i, V i ∈ body F C (p i)) ∧ ∀ i j, link C (p i) (p j) (V i) (V j) ∧
        ∃ k ∈ Icc (1:ℝ) C, ‖(V j-V i)-k • (p j-p i)‖ ≤ ε*‖p j-p i‖ := by
  let := FiniteDimensional.proper ℝ (ι × ι → E)
  let P := fun C (p : ι → E) q => directions p = q → ∃ V : ι → E, Linked F C ε p V
  have hm : ∀ C D p q, C ≤ D → P C p q → P D p q := by
    intro C D p q h hq he
    obtain ⟨V,hV⟩ := hq he
    exact ⟨V,hV.mono h⟩
  have hl (q : ι × ι → E) (_ : q ∈ closedBall 0 1) :
      ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 ((0:ι → E),q), P C z.1 z.2 := by
    obtain ⟨C,hC,h⟩ := local_angles hs (fun i => ContinuousLinearMap.proj i)
      hF hz hn hε ∅ (by simp) q
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with z hv he
    obtain ⟨V,hV,_⟩ := hv he
    exact ⟨V,hV⟩
  obtain ⟨C,hC,h⟩ := compact_parameter (isCompact_closedBall _ _) P hm hl
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp
  obtain ⟨V,hV⟩ := hp _ (directions_mem p) rfl
  exact ⟨V,hV.vertex,fun i j => ⟨hV.pair i j,_,hV.bounds (i,j),hV.error (i,j)⟩⟩

end UniqueCFT.Rigidity.Velocity
end
