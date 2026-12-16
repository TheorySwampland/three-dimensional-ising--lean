module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

/-!
# One local representative for all exterior pairings

Each distant test may use its own approximating local representative.
Hahn–Banach with the seminorm induced by the local projection then gives
one common representative. No compactness of the moving tests is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Transfer

open Submodule
open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N D : Submodule ℝ E} [N.HasOrthogonalProjection] {C : ℝ} {v : E}

theorem local_representative (hc : 0 ≤ C)
    (h : ∀ x ∈ D, |⟪v, x⟫| ≤ C * ‖N.starProjection x‖) :
    ∃ w ∈ N, ‖w‖ ≤ C ∧ ∀ x ∈ D, ⟪w, x⟫ = ⟪v, x⟫ := by
  let c : ℝ≥0 := ⟨C,hc⟩
  let p : Seminorm ℝ E := c • ((normSeminorm ℝ E).comp N.starProjection.toLinearMap)
  have hp : Continuous p := N.starProjection.continuous.norm.const_mul C
  let f := ((InnerProductSpace.toDual ℝ E) v).toLinearMap.comp D.subtype
  have hf (x : D) : ‖f x‖ ≤ p x := by
    rw [Real.norm_eq_abs]
    exact h x x.prop
  obtain ⟨g, hg, hb⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm D f hp hf
  have hnorm : ‖g‖ ≤ C := g.opNorm_le_bound hc fun x =>
    (hb x).trans (mul_le_mul_of_nonneg_left (N.norm_starProjection_apply_le x) hc)
  let w := (InnerProductSpace.toDual ℝ E).symm g
  refine ⟨N.starProjection w, N.starProjection_apply_mem _, ?_, ?_⟩
  · exact (N.norm_starProjection_apply_le w).trans
      ((LinearIsometryEquiv.norm_map _ _).trans_le hnorm)
  intro x hx
  have hk : g (x - N.starProjection x) = 0 := by
    have h' : ‖g (x - N.starProjection x)‖ ≤ C * ‖N.starProjection (x - N.starProjection x)‖ :=
      hb _
    rw [map_sub N.starProjection, N.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem x),
      sub_self, norm_zero, mul_zero] at h'
    exact norm_le_zero_iff.mp h'
  rw [map_sub, sub_eq_zero] at hk
  unfold w
  rw [inner_starProjection_left_eq_right, InnerProductSpace.toDual_symm_apply, ← hk]
  exact hg ⟨x,hx⟩

theorem directional_representative {T : Set E} (hc : 0 ≤ C) (hd : (D : Set E) ⊆ closure T)
    (h : ∀ x ∈ T, ∀ ε : ℝ, 0 < ε → ∃ b ∈ N, ‖b‖ ≤ C ∧ |⟪v, x⟫ - ⟪b, x⟫| ≤ ε) :
    ∃ w ∈ N, ‖w‖ ≤ C ∧ ∀ x ∈ D, ⟪w, x⟫ = ⟪v, x⟫ := by
  apply local_representative hc
  let A := {x : E | |⟪v, x⟫| ≤ C * ‖N.starProjection x‖}
  have hA : IsClosed A := isClosed_le
    (continuous_const.inner continuous_id).abs (N.starProjection.continuous.norm.const_mul C)
  suffices hs : T ⊆ A from fun x hx => closure_minimal hs hA (hd hx)
  intro x hx
  change |⟪v, x⟫| ≤ C * ‖N.starProjection x‖
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨b, hb, hn, ht⟩ := h x hx ε he
  have h' : |⟪b,x⟫| ≤ C * ‖N.starProjection x‖ := by
    rw [← N.starProjection_eq_self_iff.mpr hb, inner_starProjection_left_eq_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans ht, h']

end UniqueCFT.Entropy.Transfer
end
