module

public import UniqueCFT.Conformal.Spectrum.Essential
import Mathlib.Analysis.Normed.Operator.Extend

/-! Resolvents of a self-adjoint letter graph. The first coordinate of
a graph pair is bounded by the norm of the shifted output. Extending
this map from its dense range gives the resolvent on the whole space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.WightmanAxiom QFTModel.Ising3D Entropy.PulseWord.Algebra
open scoped InnerProductSpace ComplexConjugate

variable {R : WightmanFamily 2} {f : RealTest} {t : ℝ}

theorem graph_symmetric {x y : Double.Space (space R)}
    (hx : x ∈ graph R f) (hy : y ∈ graph R f) :
    ⟪x.snd,y.fst⟫_ℂ = ⟪x.fst,y.snd⟫_ℂ := by
  apply adjoint_word _ hx
  intro u
  exact (inner_conj_symm ..).symm.trans
    ((congrArg (starRingEnd ℂ) (graph_pairing R hy u)).trans (inner_conj_symm ..))

def offset (t : ℝ) : ℂ := Complex.I * t

@[simp] theorem offset_neg (t : ℝ) : offset (-t) = -offset t := by simp [offset]
@[simp] theorem offset_conj (t : ℝ) : conj (offset t) = -offset t := by simp [offset]

def shiftedGraph (R : WightmanFamily 2) (f : RealTest) (t : ℝ) :
    graph R f →ₗ[ℂ] space R :=
  ((Double.proj false).toLinearMap + offset t • (Double.proj true).toLinearMap).comp
    (graph R f).subtype

def firstGraph (R : WightmanFamily 2) (f : RealTest) : graph R f →ₗ[ℂ] space R :=
  (Double.proj true).toLinearMap.comp (graph R f).subtype

theorem shiftedGraph_apply (z : graph R f) :
    shiftedGraph R f t z = z.val.snd + offset t • z.val.fst := rfl

theorem graph_fst_bound (ht : 1 ≤ |t|) (z : graph R f) :
    ‖firstGraph R f z‖ ≤ ‖shiftedGraph R f t z‖ := by
  have he := graph_symmetric z.property z.property
  have hz : (⟪z.val.snd,z.val.fst⟫_ℂ).im = 0 := by
    have hm := congrArg Complex.im he
    have hi : (⟪z.val.snd,z.val.fst⟫_ℂ).im = -(⟪z.val.fst,z.val.snd⟫_ℂ).im :=
      inner_im_symm (𝕜 := ℂ) _ _
    linarith
  have hr : RCLike.re ⟪z.val.snd,offset t • z.val.fst⟫_ℂ = 0 := by
    rw [inner_smul_right]
    change (offset t * _).re = 0
    simp [offset,Complex.mul_re,hz]
  have hn : ‖offset t‖ = |t| := by simp [offset]
  change ‖z.val.fst‖ ≤ _
  rw [shiftedGraph_apply]
  apply le_trans (show ‖z.val.fst‖ ≤ ‖offset t • z.val.fst‖ by
    rw [norm_smul,hn]
    exact le_mul_of_one_le_left (norm_nonneg _) ht)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq (𝕜 := ℂ),hr,mul_zero,add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem Essential.dense_shift (he : Essential R f) (ht : 1 ≤ |t|) :
    DenseRange (shiftedGraph R f t) := by
  intro x
  change x ∈ (shiftedGraph R f t).range.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have hg : Double.pair y (offset t • y) ∈ graph R f := by
    apply he
    intro u
    have hz := (Submodule.mem_orthogonal _ _).mp hy _
      (LinearMap.mem_range_self (shiftedGraph R f t) ⟨_,letter_mem R f u⟩)
    change ⟪vector R (f :: u) + offset t • vector R u,y⟫_ℂ = 0 at hz
    rw [inner_add_left,inner_smul_left,offset_conj,neg_mul,← sub_eq_add_neg] at hz
    rw [inner_smul_right]
    exact sub_eq_zero.mp hz
  have hb := graph_fst_bound (t := -t) (by rwa [abs_neg]) ⟨_,hg⟩
  change ‖y‖ ≤ ‖offset t • y + offset (-t) • y‖ at hb
  rw [offset_neg,neg_smul,add_neg_cancel,norm_zero] at hb
  rw [norm_le_zero_iff.mp hb, inner_zero_left]

def resolvent (R : WightmanFamily 2) (f : RealTest) (t : ℝ) : space R →L[ℂ] space R :=
  (firstGraph R f).extendOfNorm (shiftedGraph R f t)

variable (he : Essential R f) (ht : 1 ≤ |t|)

include he ht in
theorem resolvent_apply {x y : space R} (hx : Double.pair x y ∈ graph R f) :
    resolvent R f t (y + offset t • x) = x :=
  LinearMap.extendOfNorm_eq (he.dense_shift ht)
    ⟨1,fun z => (graph_fst_bound ht z).trans_eq (one_mul _).symm⟩ ⟨_,hx⟩

include he ht in
theorem resolvent_graph (x : space R) :
    Double.pair (resolvent R f t x) (x - offset t • resolvent R f t x) ∈ graph R f := by
  let u := resolvent R f t
  have hc : Continuous (fun z => Double.pair (u z) (z - offset t • u z)) :=
    (WithLp.prod_continuous_toLp 2 (space R) (space R)).comp
      (u.continuous.prodMk (continuous_id.sub (by fun_prop)))
  refine (he.dense_shift ht).induction ?_ ((graph_closed R _).preimage hc) x
  rintro _ ⟨z,rfl⟩
  have hz : Double.pair z.val.fst z.val.snd ∈ graph R f := z.property
  rw [shiftedGraph_apply,resolvent_apply he ht hz,add_sub_cancel_right]
  exact hz

include he ht in
theorem adjoint_resolvent :
    (resolvent R f t).adjoint = resolvent R f (-t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have h := graph_symmetric (resolvent_graph he ht y)
    (resolvent_graph he (t := -t) (by rwa [abs_neg]) x)
  change ⟪y - offset t • resolvent R f t y,resolvent R f (-t) x⟫_ℂ =
      ⟪resolvent R f t y,x - offset (-t) • resolvent R f (-t) x⟫_ℂ at h
  rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,offset_neg,
    offset_conj] at h
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (sub_left_inj.mp h).symm

include he ht in
theorem graph_of_commute {B : space R →L[ℂ] space R}
    (hb : Commute B (resolvent R f t))
    {z : Double.Space (space R)} (hz : z ∈ graph R f) : Double.diag B z ∈ graph R f := by
  have h : resolvent R f t (B (z.snd + offset t • z.fst)) = B z.fst := by
    rw [← show B (resolvent R f t (z.snd + offset t • z.fst)) =
        resolvent R f t (B (z.snd + offset t • z.fst)) from
      DFunLike.congr_fun hb.eq _]
    exact congrArg B (resolvent_apply he ht (x := z.fst) (y := z.snd) hz)
  have hv := resolvent_graph he ht (B (z.snd + offset t • z.fst))
  rw [h,map_add,map_smul,add_sub_cancel_right] at hv
  exact hv

end UniqueCFT.GNS.Spectrum.Edge
end
