module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith

/-! Complementary variational tests in a real Hilbert space. It suffices
that the source vanish on the common perpendicular. No assertion about
density of the sum on other vectors is necessary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*}

/-- The gain in squared distance to a fixed source. -/
def gain (d x : E) : ℝ := 2 * ⟪d, x⟫ - ‖x‖ ^ 2

theorem gain_le (d x : E) : gain d x ≤ ‖d‖ ^ 2 := by
  have h := sq_nonneg ‖d - x‖
  rw [norm_sub_sq_real] at h
  unfold gain
  linarith

theorem gain_bdd (d : E) (f : ι → E) : BddAbove (Set.range fun i => gain d (f i)) :=
  ⟨‖d‖ ^ 2, Set.forall_mem_range.mpr (fun _ => gain_le _ _)⟩

variable [CompleteSpace E]

private theorem gain_projection (d : E) (S : Submodule ℝ E)
    (f : ι → E) (hf : Set.range f = (S : Set E)) :
    (⨆ i, gain d (f i)) = ⟪d, S.topologicalClosure.starProjection d⟫ := by
  let U := S.topologicalClosure
  let p := U.starProjection d
  have hp : p ∈ U := U.starProjection_apply_mem d
  have he (x : E) (hx : x ∈ U) : ⟪d,x⟫ = ⟪p,x⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero _ _ hx
  have hdp : ⟪d,p⟫ = ‖p‖ ^ 2 := (he p hp).trans (real_inner_self_eq_norm_sq _)
  have hz : (0 : E) ∈ Set.range f := hf.symm ▸ S.zero_mem
  obtain ⟨i, _⟩ := hz
  have hn : Nonempty ι := ⟨i⟩
  apply le_antisymm
  · refine ciSup_le fun j => ?_
    have hj : f j ∈ U :=
      subset_closure (show f j ∈ (S : Set E) by rw [← hf]; exact Set.mem_range_self _)
    change gain d (f j) ≤ ⟪d,p⟫
    rw [hdp, gain, he _ hj]
    exact gain_le p (f j)
  · have ht : IsClosed {x | gain d x ≤ ⨆ j, gain d (f j)} :=
      isClosed_le (by unfold gain; fun_prop) continuous_const
    have hh : gain d p ≤ ⨆ j, gain d (f j) := by
      apply closure_minimal _ ht (show p ∈ closure (S : Set E) from hp)
      rw [← hf]
      exact Set.forall_mem_range.mpr fun j => le_ciSup (gain_bdd d f) j
    change ⟪d,p⟫ ≤ _
    rw [gain, hdp] at hh
    rw [hdp]
    linarith

/-- Two orthogonal trial spaces exhaust the gain at a source if the
source is perpendicular to their common orthogonal complement. -/
theorem gain_split (d : E) (S T : Submodule ℝ E) (f : ι → E) (g : κ → E)
    (hf : Set.range f = (S : Set E)) (hg : Set.range g = (T : Set E))
    (ho : ∀ i j, ⟪f i, g j⟫ = 0)
    (hd : ∀ w, (∀ i, ⟪w, f i⟫ = 0) → (∀ j, ⟪w, g j⟫ = 0) → ⟪w,d⟫ = 0) :
    (⨆ i, gain d (f i)) + (⨆ j, gain d (g j)) = ‖d‖ ^ 2 := by
  rw [gain_projection d S f hf, gain_projection d T g hg]
  let p := S.topologicalClosure.starProjection d
  let q := T.topologicalClosure.starProjection d
  have hp : p ∈ closure (Set.range f) := by
    rw [hf]
    exact S.topologicalClosure.starProjection_apply_mem d
  have hq : q ∈ closure (Set.range g) := by
    rw [hg]
    exact T.topologicalClosure.starProjection_apply_mem d
  have hp' (j) : ⟪p, g j⟫ = 0 := by
    refine closure_minimal ?_ (isClosed_eq (show Continuous (fun x => ⟪x, g j⟫)
      by fun_prop) continuous_const) hp
    exact Set.forall_mem_range.mpr fun i => ho i j
  have hq' (i) : ⟪q, f i⟫ = 0 := by
    rw [real_inner_comm]
    refine closure_minimal ?_ (isClosed_eq (show Continuous (fun x => ⟪f i, x⟫)
      by fun_prop) continuous_const) hq
    exact Set.forall_mem_range.mpr fun j => ho i j
  have he : ⟪d - p - q, d⟫ = 0 := by
    apply hd
    · intro i
      rw [inner_sub_left, hq', sub_zero]
      apply Submodule.starProjection_inner_eq_zero
      exact subset_closure (show f i ∈ (S : Set E) by rw [← hf]; exact Set.mem_range_self _)
    · intro j
      rw [sub_right_comm, inner_sub_left, hp', sub_zero]
      apply Submodule.starProjection_inner_eq_zero
      exact subset_closure (show g j ∈ (T : Set E) by rw [← hg]; exact Set.mem_range_self _)
  rw [real_inner_comm, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at he
  change ⟪d,p⟫ + ⟪d,q⟫ = _
  linarith

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
