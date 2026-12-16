module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogObserve
public import UniqueCFT.Analysis.Rigidity.Velocity.LogTangent
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! A common velocity for a finite family, with logarithmic estimates on
the displacements from the origin and on all pairwise displacements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Filter Metric
open scoped Topology Classical RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {F : E → ℝ}

theorem sample (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 R) →
      ∃ V : ι → E, (∀ i, 0 ≤ fderiv ℝ F (p i) (V i)) ∧
      (∀ i, ‖V i - (-Real.log ‖p i‖) • p i‖ ≤ C * ‖p i‖) ∧
      ∀ i j, ‖V j - V i - (-Real.log ‖p j - p i‖) • (p j - p i)‖ ≤ C * ‖p j - p i‖ := by
  let P : ι → (ι → E) →L[ℝ] E := fun i => ContinuousLinearMap.proj i
  let A : ι ⊕ (ι × ι) → (ι → E) →L[ℝ] E := Sum.elim P (fun ij => P ij.2 - P ij.1)
  obtain ⟨C,hC,h⟩ := observe A (tangent_closed _ _) hF hz hn
  obtain ⟨R,hR,hp⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨C,hC,R,hR,fun p hsmall => ?_⟩
  have hpc : p ∈ closedBall (0:ι → E) R :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR.le).mpr
      fun i => mem_closedBall_zero_iff.mp (hsmall i))
  obtain ⟨V,hv,hd⟩ := hp hpc
  exact ⟨V,fun i => hv (.inl i),fun i => hd (.inl i),fun i j => hd (.inr (i,j))⟩

end UniqueCFT.Rigidity.Velocity.LogBound
end
