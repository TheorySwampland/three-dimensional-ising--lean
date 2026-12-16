module

public import UniqueCFT.Entropy.Kosaki.GermReflection

/-!
# Conditional independence from optimal prediction
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Kosaki Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N U V : Submodule ℝ E} [N.HasOrthogonalProjection]

theorem separation_of_best (hi : N ≤ V)
    (h : ∀ x ∈ U, ∀ y ∈ V, dist x (N.starProjection x) ≤ dist x y) :
    GermSeparation N U V := by
  intro x hx y hy
  have hp := hi (N.starProjection_apply_mem x)
  have hbest : ‖x - N.starProjection x‖ = ⨅ z : V, ‖x - z‖ := by
    refine le_antisymm (le_ciInf fun z => ?_) (ciInf_le
      ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨_, hp⟩ : V))
    simpa only [dist_eq_norm] using h x hx z z.property
  have hz := (V.norm_eq_iInf_iff_inner_eq_zero hp).mp hbest y hy
  have hz' := starProjection_inner_eq_zero y _ (N.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero] at hz hz'
  rw [hz, real_inner_comm, hz', real_inner_comm]

end UniqueCFT.Entropy.Transfer
end
