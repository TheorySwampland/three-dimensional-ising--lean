module

public import UniqueCFT.Analysis.Modular.Graph
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module

/-! Bounded coordinates of the Tomita graph projection. The half-sum
of the two real projections is complex linear. Their half-difference
is conjugate linear. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Real orthogonal projection onto a closed real subspace. -/
def proj (K : ClosedSubmodule ℝ E) : E →L[ℝ] E := K.toSubmodule.starProjection

theorem proj_mem (K : ClosedSubmodule ℝ E) (x : E) : proj K x ∈ K :=
  Submodule.starProjection_apply_mem _ x

theorem proj_eq_self {K : ClosedSubmodule ℝ E} {x : E} : proj K x = x ↔ x ∈ K :=
  Submodule.starProjection_eq_self_iff

theorem proj_idem (K : ClosedSubmodule ℝ E) (x : E) : proj K (proj K x) = proj K x :=
  proj_eq_self.mpr (proj_mem K x)

theorem proj_symm (K : ClosedSubmodule ℝ E) (x y : E) :
    ⟪proj K x, y⟫_ℝ = ⟪x, proj K y⟫_ℝ :=
  K.toSubmodule.inner_starProjection_left_eq_right x y

theorem proj_perp (K : ClosedSubmodule ℝ E) (x : E) : proj Kᗮ x = x - proj K x := by
  change K.toSubmoduleᗮ.starProjection x = x - K.toSubmodule.starProjection x
  rw [Submodule.starProjection_orthogonal]
  rfl

theorem proj_inner (K : ClosedSubmodule ℝ E) (x : E) :
    ⟪proj K x, x⟫_ℝ = ‖proj K x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← proj_symm, proj_idem]

theorem proj_mul_I (K : ClosedSubmodule ℝ E) (x : E) :
    proj K.mulI (I • x) = I • proj K x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mulI_mem (proj_mem K x))
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_mulI_iff.mp hv
  rw [← smul_sub, inner_real_eq_re_inner, inner_smul_left, inner_smul_right,
    ← mul_assoc, Complex.conj_I, neg_mul, I_mul_I, neg_neg, one_mul]
  exact Submodule.starProjection_inner_eq_zero x w (show w ∈ K.toSubmodule from hw)

theorem proj_I (K : ClosedSubmodule ℝ E) (x : E) :
    proj K (I • x) = I • proj K.mulI x := by
  simpa only [mulI_mulI_eq] using proj_mul_I K.mulI x

/-- The diagonal block of the graph projection as a real map. -/
def diagonal (S : StandardSubspace E) : E →L[ℝ] E :=
  (1/2 : ℝ) • (proj S.toClosedSubmodule + proj S.toClosedSubmodule.mulI)

/-- The off-diagonal block of the graph projection. -/
def flip (S : StandardSubspace E) : E →L[ℝ] E :=
  (1/2 : ℝ) • (proj S.toClosedSubmodule - proj S.toClosedSubmodule.mulI)

variable (S : StandardSubspace E)

theorem diagonal_apply (x : E) : diagonal S x =
    (1/2 : ℝ) • (proj S.toClosedSubmodule x + proj S.toClosedSubmodule.mulI x) := rfl

theorem flip_apply (x : E) : flip S x =
    (1/2 : ℝ) • (proj S.toClosedSubmodule x - proj S.toClosedSubmodule.mulI x) := rfl

theorem diagonal_I (x : E) : diagonal S (I • x) = I • diagonal S x := by
  rw [diagonal_apply, proj_I, proj_mul_I, add_comm, ← smul_add, smul_comm, ← diagonal_apply]

theorem flip_I (x : E) : flip S (I • x) = -I • flip S x := by
  rw [flip_apply, proj_I, proj_mul_I, ← smul_sub, ← neg_sub, smul_comm, smul_neg, smul_neg,
    neg_smul, ← flip_apply]

theorem diagonal_smul (z : ℂ) (x : E) : diagonal S (z • x) = z • diagonal S x := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul,
    diagonal_I, ← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul, Complex.re_add_im]

/-- The bounded transform (1 + Δ)⁻¹ attached to the standard subspace.
All spectral cuts below use only this bounded self-adjoint operator. -/
def transform : E →L[ℂ] E where
  toFun := diagonal S
  map_add' := map_add _
  map_smul' := diagonal_smul S
  cont := (diagonal S).continuous

theorem transform_apply (x : E) : transform S x =
    (1/2 : ℝ) • (proj S.toClosedSubmodule x + proj S.toClosedSubmodule.mulI x) := rfl

theorem transform_symm_real (x y : E) :
    ⟪transform S x, y⟫_ℝ = ⟪x, transform S y⟫_ℝ := by
  simp only [transform_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, proj_symm]

theorem flip_symm (x y : E) : ⟪flip S x, y⟫_ℝ = ⟪x, flip S y⟫_ℝ := by
  simp only [flip_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, proj_symm]

theorem transform_selfAdjoint : IsSelfAdjoint (transform S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  apply Complex.ext
  · exact transform_symm_real S x y
  · have h := transform_symm_real S x (I • y)
    simp only [inner_real_eq_re_inner, map_smul, inner_smul_right, Complex.I_mul_re, neg_inj] at h
    exact h

/-- The off-diagonal block squares to C minus C squared. -/
theorem flip_flip (x : E) :
    flip S (flip S x) = transform S x - transform S (transform S x) := by
  simp only [flip_apply, transform_apply, map_smul, map_sub, map_add, proj_idem]
  module

/-- The complementary standard subspace exchanges the two ends of the
spectrum of the transform. -/
theorem transform_complement (x : E) :
    transform S.symplComp x = x - transform S x := by
  change (1/2 : ℝ) • (proj S.toClosedSubmodule.symplComp x +
    proj S.toClosedSubmodule.symplComp.mulI x) = _
  rw [mulI_symplComp, symplComp, symplComp, mulI_mulI_eq, proj_perp, proj_perp, transform_apply]
  module

theorem flip_complement (x : E) : flip S.symplComp x = flip S x := by
  change (1/2 : ℝ) • (proj S.toClosedSubmodule.symplComp x -
    proj S.toClosedSubmodule.symplComp.mulI x) = _
  rw [mulI_symplComp, symplComp, symplComp, mulI_mulI_eq, proj_perp, proj_perp, flip_apply]
  module

variable {S} {x y : E}

/-- The two blocks satisfy the graph equation at every domain vector. -/
theorem Graph.equation (h : Graph S x y) : flip S y = x - transform S x := by
  have h₁ := proj_eq_self.mpr h.1
  have h₂ := proj_eq_self.mpr h.2
  rw [map_add] at h₁
  rw [map_sub] at h₂
  rw [flip_apply, transform_apply]
  rw [show proj S.toClosedSubmodule y = x + y - proj S.toClosedSubmodule x from
      eq_sub_of_add_eq' h₁,
    show proj S.toClosedSubmodule.mulI y = proj S.toClosedSubmodule.mulI x - (x - y) from
      by rw [← h₂, sub_sub_cancel]]
  module

end UniqueCFT.Modular
end
