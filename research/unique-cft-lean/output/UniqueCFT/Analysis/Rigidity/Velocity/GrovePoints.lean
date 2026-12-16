module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogEnergy
public import UniqueCFT.Analysis.Rigidity.Velocity.LogNormalize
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

theorem sample_energy (hF : AnalyticAt ℝ F 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 R) →
      ∃ V : ι → E, (∀ i, (-Real.log (F (p i)) - C) * F (p i) ≤ fderiv ℝ F (p i) (V i)) ∧
      (∀ i, ‖V i - (-Real.log ‖p i‖) • p i‖ ≤ C * ‖p i‖) ∧
      ∀ i j, ‖V j - V i - (-Real.log ‖p j - p i‖) • (p j - p i)‖ ≤ C * ‖p j - p i‖ := by
  let P : ι → (ι → E) →L[ℝ] E := fun i => ContinuousLinearMap.proj i
  let A : ι ⊕ (ι × ι) → (ι → E) →L[ℝ] E := Sum.elim P (fun ij => P ij.2 - P ij.1)
  obtain ⟨C,hC,h⟩ := observe_energy A (tangent_closed _ _) hF hn
  obtain ⟨R,hR,hp⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨C,hC,R,hR,fun p hsmall => ?_⟩
  have hpc : p ∈ closedBall (0:ι → E) R :=
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR.le).mpr
      fun i => mem_closedBall_zero_iff.mp (hsmall i))
  obtain ⟨V,hv,hd⟩ := hp hpc
  exact ⟨V,fun i => hv (.inl i),fun i => hd (.inl i),fun i j => hd (.inr (i,j))⟩

end UniqueCFT.Rigidity.Velocity.LogBound

namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric LogBound
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem ball_sample (hF : AnalyticAt ℝ F 0) (_hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (N : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ {ι : Type} [Fintype ι] (p : ι → E),
      (∀ i, p i ∈ closedBall 0 R) → ∀ s : Finset ι, s.card ≤ N →
      ∃ V : ι → E, (∀ i ∈ s, (-Real.log (F (p i)) - C) * F (p i) ≤ fderiv ℝ F (p i) (V i) ∧
        ‖V i - frequency (p i) • p i‖ ≤ C * ‖p i‖) ∧
        ∀ i j, i ∈ s → j ∈ s →
          ‖V i - V j - frequency (p i - p j) • (p i - p j)‖ ≤ C * ‖p i - p j‖ := by
  obtain ⟨C,hC,R,hR,h⟩ := sample_energy (ι := Fin N) hF hn
  refine ⟨C,hC,R,hR,?_⟩
  intro ι _ p hp s hs
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let y : Fin N → closedBall (0:E) R :=
    Function.extend e (fun i => ⟨p i.val,hp i.val⟩) (fun _ => ⟨0,mem_closedBall_self hR.le⟩)
  let q := fun j => (y j).val
  have hq (i : ι) (hi : i ∈ s) : q (e ⟨i,hi⟩) = p i := by
    unfold q y
    rw [e.injective.extend_apply]
  obtain ⟨W,hW,hw,hd⟩ := h q fun j => (y j).property
  let V := fun i => if hi : i ∈ s then W (e ⟨i,hi⟩) else 0
  have hv (i : ι) (hi : i ∈ s) : W (e ⟨i,hi⟩) = V i := by simp only [V,dite_eq_left hi]
  refine ⟨V,fun i hi => ?_,fun i j hi hj => ?_⟩
  · rw [← hv i hi, ← hq i hi]
    exact ⟨hW _,hw _⟩
  rw [← hv i hi,← hv j hj,← hq i hi,← hq j hj]
  exact hd _ _

end UniqueCFT.Rigidity.Velocity.Grove
end
