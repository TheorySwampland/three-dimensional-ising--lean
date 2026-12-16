module

public import UniqueCFT.Entropy.Kosaki.Kaplansky.Orbit
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real graph transform and its sharp norm bound.
The second component of the graph projection of `(x,0)` has norm
at most half the norm of `x`. The argument uses only orthogonality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Kaplansky

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev PairSpace (H : Type*) := WithLp 2 (H × H)

def graphSpace (a : H →L[ℝ] H) : Submodule ℝ (PairSpace H) :=
  (WithLp.sndL 2 ℝ H H - a.comp (WithLp.fstL 2 ℝ H H)).ker

theorem mem_graphSpace (a : H →L[ℝ] H) (x : PairSpace H) :
    x ∈ graphSpace a ↔ x.snd = a x.fst := sub_eq_zero

def inject : H →L[ℝ] PairSpace H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ H H)

variable [CompleteSpace H]

instance graph_projection (a : H →L[ℝ] H) : (graphSpace a).HasOrthogonalProjection := by
  have h : IsClosed (graphSpace a : Set (PairSpace H)) := ContinuousLinearMap.isClosed_ker _
  have hc : CompleteSpace (graphSpace a) := h.completeSpace_coe
  infer_instance

def base (a : H →L[ℝ] H) : H →L[ℝ] H :=
  (WithLp.fstL 2 ℝ H H).comp ((graphSpace a).starProjection.comp inject)

def clip (a : H →L[ℝ] H) : H →L[ℝ] H := a * base a

theorem clip_apply (a : H →L[ℝ] H) (x : H) : clip a x = a (base a x) := rfl

theorem normal (a : H →L[ℝ] H) (x : H) : base a x + star a (clip a x) = x := by
  let p := (graphSpace a).starProjection
  have he : (p (inject x)).ofLp.2 = clip a x :=
    (mem_graphSpace a _).mp ((graphSpace a).starProjection_apply_mem (inject x))
  apply ext_inner_left ℝ
  intro v
  let y : PairSpace H := WithLp.toLp 2 (v,a v)
  have hy : y ∈ graphSpace a := (mem_graphSpace a _).mpr rfl
  have hu : ⟪y,inject x - p (inject x)⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := graphSpace a) (inject x)) y hy
  rw [inner_sub_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply, he] at hu
  change ⟪v,x⟫ + ⟪a v,(0 : H)⟫ - (⟪v,base a x⟫ + ⟪a v,clip a x⟫) = 0 at hu
  rw [inner_zero_right, add_zero, sub_eq_zero] at hu
  rw [inner_add_right, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact hu.symm

theorem base_norm (a : H →L[ℝ] H) (x : H) : ‖base a x‖ ≤ ‖x‖ :=
  (WithLp.norm_fst_le H _).trans
    (((graphSpace a).norm_starProjection_apply_le (inject x)).trans_eq
      (WithLp.norm_toLp_fst 2 H H x))

theorem norm_difference (a : H →L[ℝ] H) (v : H) :
    ‖v + star a (a v)‖^2 = ‖v - star a (a v)‖^2 + 4 * ‖a v‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  ring

theorem solve (a : H →L[ℝ] H) (v : H) : base a (v + star a (a v)) = v := by
  let x := v + star a (a v)
  have he : base a x - v + star a (a (base a x - v)) = 0 := by
    rw [map_sub, map_sub, ← add_sub_add_comm, ← clip_apply, normal, sub_self]
  have hh := norm_difference a (base a x - v)
  rw [he, norm_zero] at hh
  have hv : ‖base a x - v - star a (a (base a x - v))‖ = 0 := by
    nlinarith only [hh, sq_nonneg ‖a (base a x - v)‖]
  rw [norm_eq_zero, sub_eq_zero] at hv
  rw [← hv, ← two_smul ℝ _] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left two_ne_zero)

theorem clip_norm (a : H →L[ℝ] H) : ‖clip a‖ ≤ 1 / 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have he := norm_difference a (base a x)
  rw [← clip_apply, normal] at he
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by linarith only [he, sq_nonneg ‖base a x - star a (clip a x)‖])

theorem clip_star (a : H →L[ℝ] H) : clip (star a) = star (clip a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint (clip a), ContinuousLinearMap.adjoint_inner_left]
  have hx := normal (star a) x
  rw [star_star] at hx
  conv_lhs => arg 3; rw [← normal a y]
  conv_rhs => arg 2; rw [← hx]
  rw [inner_add_right, inner_add_left]
  apply congrArg₂ (· + ·)
  · rw [clip_apply, clip_apply]
    exact ContinuousLinearMap.adjoint_inner_left a _ _
  · exact ContinuousLinearMap.adjoint_inner_right a _ _

end UniqueCFT.Entropy.Kosaki.Kaplansky
end
