module

public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
public import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith

/-! The compatibility relation is closed and convex in its two
velocity variables. Projecting a compact set of compatible pairs
onto the first coordinate gives the refinement at a chosen neighbor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C a b : ℝ} {x y u v u' v' : E} {S : Set E} {K : E → Set E}

private theorem bound_pair {d u v : ℝ} (hu : u ≤ d) (hv : v ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) : a*u+b*v ≤ d := by
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans_eq
    (by rw [← add_mul,he,one_mul])

private theorem lower_pair {d u v : ℝ} (hu : d ≤ u) (hv : d ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) : d ≤ a*u+b*v := by
  exact le_trans (le_of_eq (by rw [← add_mul,he,one_mul] : d = a*d+b*d))
    (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb))

private theorem norm_pair {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) : ‖a • u+b • v‖ ≤ r := by
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
  exact bound_pair hu hv ha hb he

theorem body_convex (F : E → ℝ) (C : ℝ) (x : E) : Convex ℝ (body F C x) := by
  intro u hu v hv a b ha hb he
  refine ⟨norm_pair hu.1 hv.1 ha hb he,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact lower_pair hu.2.1 hv.2.1 ha hb he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact lower_pair hu.2.2 hv.2.2 ha hb he

theorem body_compact [FiniteDimensional ℝ E] (F : E → ℝ) (C : ℝ) (x : E) :
    IsCompact (body F C x) := by
  refine (isCompact_closedBall (0:E) (C*‖x‖)).of_isClosed_subset ?_ (fun _ hu =>
    mem_closedBall_zero_iff.mpr hu.1)
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (innerSL ℝ x).continuous).inter
      (isClosed_le continuous_const (fderiv ℝ F x).continuous))

theorem link.mix (h : link C x y u v) (h' : link C x y u' v')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    link C x y (a • u+b • u') (a • v+b • v') := by
  unfold link
  rw [add_sub_add_comm,← smul_sub,← smul_sub,inner_add_right,real_inner_smul_right,
    real_inner_smul_right]
  exact ⟨lower_pair h.1 h'.1 ha hb he,norm_pair h.2 h'.2 ha hb he⟩

theorem link_closed (C : ℝ) (x y : E) : IsClosed {p : E × E | link C x y p.1 p.2} := by
  have h : Continuous (fun p : E × E => p.2-p.1) := continuous_snd.sub continuous_fst
  exact (isClosed_le continuous_const ((innerSL ℝ (y-x)).continuous.comp h)).inter
    (isClosed_le h.norm continuous_const)

def partner (C : ℝ) (K : E → Set E) (x y : E) :=
  {u ∈ K x | ∃ v ∈ K y, link C x y u v}

theorem partner_compact (h : ∀ x, IsCompact (K x)) (x y : E) :
    IsCompact (partner C K x y) := by
  have he : partner C K x y = Prod.fst '' ((K x ×ˢ K y) ∩ {p : E × E | link C x y p.1 p.2}) := by
    ext u
    constructor
    · rintro ⟨hu,v,hv,hl⟩
      exact ⟨(u,v),⟨⟨hu,hv⟩,hl⟩,rfl⟩
    rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hl⟩,rfl⟩
    exact ⟨hu,v,hv,hl⟩
  rw [he]
  exact (((h x).prod (h y)).inter_right (link_closed C x y)).image continuous_fst

theorem refine_compact (h : ∀ x, IsCompact (K x)) (k : ℕ) (x : E) :
    IsCompact (refine S C k K x) := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    let W := refine S C k K
    have he : refine S C (k+1) K x = W x ∩ ⋂ y : S, partner C W x y := by
      ext u
      exact ⟨fun hu => ⟨hu.1,mem_iInter.mpr fun y => ⟨hu.1,hu.2 y y.property⟩⟩,
        fun hu => ⟨hu.1,fun y hy => (mem_iInter.mp hu.2 ⟨y,hy⟩).2⟩⟩
    rw [he]
    exact (ih x).inter_right (isClosed_iInter fun _ => (partner_compact ih _ _).isClosed)

theorem refine_convex (h : ∀ x, Convex ℝ (K x)) (k : ℕ) (x : E) :
    Convex ℝ (refine S C k K x) := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    intro u hu v hv a b ha hb he
    refine ⟨ih x hu.1 hv.1 ha hb he,fun y hy => ?_⟩
    obtain ⟨u',hu',hh⟩ := hu.2 y hy
    obtain ⟨v',hv',hk⟩ := hv.2 y hy
    exact ⟨_,ih y hu' hv' ha hb he,hh.mix hk ha hb he⟩

end UniqueCFT.Rigidity.Velocity
end
