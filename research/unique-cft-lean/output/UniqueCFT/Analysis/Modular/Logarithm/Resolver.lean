module

public import UniqueCFT.Analysis.Modular.Logarithm.Score
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Resolvent vectors for the weighted graph. The second component
determines the modular conjugation, even when the first component is
not known explicitly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter ClosedSubmodule
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E) {t : ℝ}

/-- Inverse of the bounded denominator of the graph resolvent. -/
def resolver (t : ℝ) : E →L[ℂ] E :=
  cfc (fun s : ℝ => (1 - s + t * s)⁻¹) (transform S)

private theorem continuous_resolver (ht : 0 < t) :
    ContinuousOn (fun s : ℝ => (1 - s + t * s)⁻¹) (spectrum ℝ (transform S)) :=
  ContinuousOn.inv₀ (by fun_prop) (fun _ hs => (denominator_pos ht (spectrum_transform S hs)).ne')

private theorem resolver_left (ht : 0 < t) :
    resolver S t * (1 - transform S + t • transform S) = 1 := by
  have hf : (1 - transform S + t • transform S) =
      cfc (fun s : ℝ => 1 - s + t * s) (transform S) := by
    conv_lhs => rw [← cfc_id ℝ _ (transform_selfAdjoint S),
      ← cfc_one ℝ _ (transform_selfAdjoint S)]
    rw [← cfc_sub _ _ _ (by fun_prop) (by fun_prop), ← cfc_const_mul _ _ _ (by fun_prop),
      ← cfc_add _ _ _ (by fun_prop) (by fun_prop)]
    rfl
  rw [hf, resolver, ← cfc_mul _ _ _ (continuous_resolver S ht) (by fun_prop)]
  refine (cfc_congr (g := (1 : ℝ → ℝ)) ?_).trans (cfc_one ℝ _ (transform_selfAdjoint S))
  exact fun _ hs => inv_mul_cancel₀ (denominator_pos ht (spectrum_transform S hs)).ne'

theorem resolver_step (ht : 0 < t) :
    resolver S t x = x + (1 - t) • resolver S t (transform S x) := by
  have h := DFunLike.congr_fun (resolver_left S ht) x
  rw [mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add,
    map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul] at h
  rw [sub_smul, one_smul]
  apply eq_add_of_sub_eq
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  exact h

theorem resolver_tendsto :
    Tendsto (fun t => resolver S t x) (𝓝[>] 1) (𝓝 x) := by
  have hc : Tendsto (fun t : ℝ => ‖1 - t‖ * ‖transform S x‖) (𝓝[>] 1) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [sub_self, norm_zero, zero_mul] using
      ((hi.const_sub (1 : ℝ)).norm.mul_const ‖transform S x‖)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 1 < t at ht
  have hr : ‖resolver S t‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro s hs
    have hn : 1 ≤ 1 - s + t * s := by nlinarith [(spectrum_transform S hs).1]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hn))]
    exact inv_le_one_of_one_le₀ hn
  rw [resolver_step S x (one_pos.trans ht), add_sub_cancel_left, norm_smul]
  exact mul_le_mul_of_nonneg_left (((resolver S t).le_of_opNorm_le hr _).trans_eq
    (one_mul _)) (norm_nonneg _)

/-- The deficit from the extremal value is a weighted squared distance. -/
theorem resolver_score (ht : 0 < t) (u v : E) (hu : Graph S u v) :
    2 * (⟪x,u⟫_ℂ).re - (t * ‖u‖ ^ 2 + ‖v‖ ^ 2) = resValue S x t -
      (t * ‖u - transform S (resolver S t x)‖ ^ 2 + ‖v - flip S (resolver S t x)‖ ^ 2) := by
  obtain ⟨w, hw, he⟩ := exists_solution S x ht
  have hr : resolver S t x = w := by
    have hl := DFunLike.congr_fun (resolver_left S ht) w
    rw [mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, smul_apply] at hl
    rw [hw]
    exact hl
  rw [hr]
  have hn (a b : E) (ha : Graph S a b) :
      ⟪x, a⟫_ℝ = t * ⟪a, transform S w⟫_ℝ + ⟪b, flip S w⟫_ℝ := by
    rw [hw, real_inner_comm, inner_add_right, inner_sub_right, real_inner_smul_right,
      ← flip_symm, ha.equation, inner_sub_left, transform_symm_real]
    ring
  have hm := hn _ _ (transform_graph S w)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hm
  rw [← inner_real_eq_re_inner, hn u v hu, he, hm, norm_sub_sq_real, norm_sub_sq_real]
  ring

end UniqueCFT.Modular.Logarithm
end
