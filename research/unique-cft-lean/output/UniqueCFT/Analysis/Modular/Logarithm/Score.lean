module

public import UniqueCFT.Analysis.Modular.Logarithm.Basic
public import UniqueCFT.Analysis.Modular.Logarithm.Scalar
public import UniqueCFT.Analysis.Modular.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A variational formula for the resolvent. The exact optimizer is a
vector in the closed Tomita graph. Its approximation in the graph norm
suffices to take the supremum over bounded algebra elements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter ClosedSubmodule
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {t : ℝ}

section Graph

variable (S : StandardSubspace E) (x : E)

/-- Solve the bounded equation for the resolvent on the compact
transform spectrum. -/
theorem exists_solution (ht : 0 < t) :
    ∃ z : E, x = z - transform S z + t • transform S z ∧
      resValue S x t = ⟪x, transform S z⟫_ℝ := by
  let f (s : ℝ) := 1 - s + t * s
  let g (s : ℝ) := (f s)⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  have hp (s : ℝ) (hs : s ∈ spectrum ℝ (transform S)) : 0 < f s :=
    denominator_pos ht (spectrum_transform S hs)
  have hg : ContinuousOn g (spectrum ℝ (transform S)) :=
    hf.continuousOn.inv₀ (fun s hs => (hp s hs).ne')
  have ht' := transform_selfAdjoint S
  have hl : cfc f (transform S) = 1 - transform S + t • transform S := by
    conv_rhs => rw [← cfc_id ℝ _ ht', ← cfc_one ℝ _ ht']
    rw [← cfc_sub _ _ _ (by fun_prop) (by fun_prop),
      ← cfc_const_mul _ _ _ (by fun_prop), ← cfc_add _ _ _ (by fun_prop) (by fun_prop)]
    rfl
  have he : cfc f (transform S) * cfc g (transform S) = 1 := by
    rw [← cfc_mul _ _ _ hf.continuousOn hg]
    refine (cfc_congr (g := (1 : ℝ → ℝ)) ?_).trans (cfc_one ℝ _ ht')
    exact fun s hs => mul_inv_cancel₀ (hp s hs).ne'
  have hr : cfc (fun s : ℝ => s / (1 - s + t * s)) (transform S) =
      transform S * cfc g (transform S) := by
    conv_rhs => lhs; rw [← cfc_id ℝ _ ht']
    rw [← cfc_mul _ _ _ (by fun_prop) hg]
    exact cfc_congr fun s _ => div_eq_mul_inv _ _
  refine ⟨cfc g (transform S) x, ?_, ?_⟩
  · have hv := DFunLike.congr_fun he x
    rw [hl, mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, smul_apply,
      one_apply_eq_self] at hv
    exact hv.symm
  · rw [resValue, hr, mul_apply_eq_comp, inner_real_eq_re_inner]

/-- The residual is the squared distance to a single point on the
weighted graph. In particular this gives the upper bound and a recovery
sequence without a norm bound on the approximants. -/
theorem graph_score (ht : 0 < t) :
    ∃ y z : E, Graph S y z ∧ ∀ u v : E, Graph S u v →
      2 * (⟪x, u⟫_ℂ).re - (t * ‖u‖ ^ 2 + ‖v‖ ^ 2) =
        resValue S x t - (t * ‖u - y‖ ^ 2 + ‖v - z‖ ^ 2) := by
  obtain ⟨w, hw, he⟩ := exists_solution S x ht
  have hn (u v : E) (hu : Graph S u v) :
      ⟪x, u⟫_ℝ = t * ⟪u, transform S w⟫_ℝ + ⟪v, flip S w⟫_ℝ := by
    rw [hw, real_inner_comm, inner_add_right, inner_sub_right, real_inner_smul_right,
      ← flip_symm, hu.equation, inner_sub_left, transform_symm_real]
    ring
  have hm := hn _ _ (transform_graph S w)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hm
  refine ⟨_, _, transform_graph S w, fun u v hu => ?_⟩
  rw [← inner_real_eq_re_inner, hn u v hu, he, hm, norm_sub_sq_real, norm_sub_sq_real]
  ring

end Graph

/-- The resolvent value is precisely the supremum of the quadratic
scores of algebra elements at the vacuum. -/
theorem resValue_eq (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (x : E)
    {t : ℝ} (ht : 0 < t) :
    resValue (standard h h') x t = ⨆ X : ↥M,
      2 * (⟪x, X.val Ω⟫_ℂ).re - (t * ‖X.val Ω‖ ^ 2 + ‖star X.val Ω‖ ^ 2) := by
  let S := standard h h'
  let score (X : ↥M) := 2 * (⟪x, X.val Ω⟫_ℂ).re -
    (t * ‖X.val Ω‖ ^ 2 + ‖star X.val Ω‖ ^ 2)
  obtain ⟨y, z, hg, he⟩ := graph_score S x ht
  have hu (X : ↥M) : score X ≤ resValue S x t := by
    unfold score
    rw [he _ _ (local_graph h h' X.property)]
    exact sub_le_self _ (add_nonneg (mul_nonneg ht.le (sq_nonneg _)) (sq_nonneg _))
  refine le_antisymm ?_ (ciSup_le hu)
  obtain ⟨A, hA, ha, hb⟩ := graph_approx h h' hg
  have hv : Tendsto (fun n => score ⟨A n, hA n⟩) atTop (𝓝 (resValue S x t)) := by
    have hv := ((((ha.sub_const y).norm.pow 2).const_mul t).add
      ((hb.sub_const z).norm.pow 2)).const_sub (resValue S x t)
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero] at hv
    exact hv.congr fun n => (he _ _ (local_graph h h' (hA n))).symm
  have hbd : BddAbove (Set.range score) := ⟨resValue S x t, Set.forall_mem_range.mpr hu⟩
  exact le_of_tendsto' hv fun n => le_ciSup hbd ⟨A n, hA n⟩

end UniqueCFT.Modular.Logarithm
end
