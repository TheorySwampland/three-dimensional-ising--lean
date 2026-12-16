module

public import UniqueCFT.Entropy.WordDouble
import Mathlib.Tactic.Linarith

/-!
# A bounded transform from a graph projection

For a bounded operator `a`, the projection of `(x,0)` onto its graph is
`(v,a v)` with `v + a* a v = x`. The second component is a contraction
in every von Neumann algebra containing `a`. It approximates `a` with
a cubic error near zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def graphSpace (a : H →L[ℂ] H) : Submodule ℂ (Space H) :=
  ((proj false) - a.comp (proj true)).ker

theorem mem_graphSpace (a : H →L[ℂ] H) (x : Space H) :
    x ∈ graphSpace a ↔ x.snd = a x.fst :=
  sub_eq_zero

variable [CompleteSpace H]

instance graphSpace_projection (a : H →L[ℂ] H) : (graphSpace a).HasOrthogonalProjection := by
  have h : IsClosed (graphSpace a : Set (Space H)) :=
    ContinuousLinearMap.isClosed_ker _
  have hc : CompleteSpace (graphSpace a) := h.completeSpace_coe
  infer_instance

def base (a : H →L[ℂ] H) := entry (graphSpace a).starProjection true true

def clip (a : H →L[ℂ] H) := entry (graphSpace a).starProjection false true

theorem clip_apply (a : H →L[ℂ] H) (x : H) : clip a x = a (base a x) :=
  (mem_graphSpace a _).mp ((graphSpace a).starProjection_apply_mem (put true x))

theorem orthogonal_iff (a : H →L[ℂ] H) (x : Space H) :
    x ∈ (graphSpace a)ᗮ ↔ x.fst + (star a) x.snd = 0 := by
  have e (v : H) :
      inner ℂ (pair v (a v)) x = inner ℂ v (x.fst + (star a) x.snd) := by
    rw [WithLp.prod_inner_apply, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right, ← e]
    exact (Submodule.mem_orthogonal _ _).mp h _ ((mem_graphSpace a _).mpr rfl)
  · intro h
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    have he : u = pair u.fst (a u.fst) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl ((mem_graphSpace a u).mp hu))
    rw [he, e, h, inner_zero_right]

theorem normal (a : H →L[ℂ] H) (x : H) : base a x + (star a) (clip a x) = x := by
  have he := (orthogonal_iff a _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := graphSpace a) (put true x))
  change x - base a x + (star a) (0 - clip a x) = 0 at he
  rw [zero_sub, map_neg, ← sub_eq_add_neg, sub_sub, sub_eq_zero] at he
  exact he.symm

theorem solve (a : H →L[ℂ] H) {x v : H} (hv : v + (star a) (a v) = x) :
    base a x = v := by
  have he : (graphSpace a).starProjection (put true x) = pair v (a v) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal ((mem_graphSpace a _).mpr rfl)
    apply (orthogonal_iff _ _).mpr
    change x - v + (star a) (0 - a v) = 0
    rw [zero_sub, map_neg, ← sub_eq_add_neg, sub_sub, hv, sub_self]
  exact congrArg WithLp.fst he

theorem base_norm (a : H →L[ℂ] H) (x : H) : ‖base a x‖ ≤ ‖x‖ :=
  (WithLp.norm_fst_le H _).trans
    (((graphSpace a).norm_starProjection_apply_le (put true x)).trans_eq
      (WithLp.norm_toLp_fst 2 H H x))

theorem clip_norm (a : H →L[ℂ] H) : ‖clip a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (WithLp.norm_snd_le H _).trans
    (((graphSpace a).norm_starProjection_apply_le (put true x)).trans_eq
      (WithLp.norm_toLp_fst 2 H H x))

theorem clip_norm_le (a : H →L[ℂ] H) (x : H) : ‖clip a x‖ ≤ ‖a‖ * ‖x‖ := by
  rw [clip_apply]
  exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (base_norm a x) (norm_nonneg _))

theorem clip_error (a : H →L[ℂ] H) : ‖a - clip a‖ ≤ ‖a‖ ^ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (norm_nonneg _) _)
  intro x
  have he : (a - clip a) x = a ((star a) (clip a x)) := by
    change a x - clip a x = _
    rw [eq_sub_iff_add_eq'.mpr (normal a x), map_sub, ← clip_apply]
  rw [he, pow_succ, sq, mul_assoc, mul_assoc]
  apply (a.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ha : ‖star a‖ = ‖a‖ := ContinuousLinearMap.adjoint.norm_map _
  refine ((star a).le_opNorm _).trans ?_
  rw [ha]
  exact mul_le_mul_of_nonneg_left (clip_norm_le a x) (norm_nonneg _)

theorem clip_star (a : H →L[ℂ] H) : clip (star a) = star (clip a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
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

theorem clip_mem {A : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ A) : clip a ∈ A := by
  rw [← A.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb
  have he := (VonNeumannAlgebra.mem_commutant_iff.mp hb _ ha).symm
  have hs := (VonNeumannAlgebra.mem_commutant_iff.mp hb _ (star_mem ha)).symm
  have hc (x : H) : b (a x) = a (b x) := congrArg (fun t : H →L[ℂ] H => t x) he
  have hd (x : H) : b ((star a) x) = (star a) (b x) :=
    congrArg (fun t : H →L[ℂ] H => t x) hs
  apply ContinuousLinearMap.ext
  intro x
  have hv : base a (b x) = b (base a x) := by
    apply solve
    rw [← hc, ← hd, ← map_add, ← clip_apply, normal]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, clip_apply, clip_apply, hv, hc]

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
