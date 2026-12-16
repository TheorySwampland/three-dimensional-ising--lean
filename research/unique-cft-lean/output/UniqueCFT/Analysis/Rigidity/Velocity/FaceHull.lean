module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Tactic.FunProp

/-! The compact convex hull of a family of directions and the lineality
space of its conical hull. Convex combinations outside this face stay
outside it. On the face every nonzero vector has a negative test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

private def mixtures (S : Set E) (m : ℕ) :=
  (fun z : (Fin m → E) × (Fin m → ℝ) => ∑ i, z.2 i • z.1 i) ''
    ({p | ∀ i, p i ∈ S} ×ˢ ({w | ∀ i, w i ∈ Icc (0:ℝ) 1} ∩ {w | ∑ i, w i = 1}))

private theorem compact_mixtures (h : IsCompact S) (m : ℕ) : IsCompact (mixtures S m) := by
  have hp : IsCompact {p : Fin m → E | ∀ i, p i ∈ S} :=
    isCompact_pi_infinite fun _ => h
  have hw : IsCompact {w : Fin m → ℝ | ∀ i, w i ∈ Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hs : IsClosed {w : Fin m → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact (hp.prod (hw.inter_right hs)).image (by fun_prop)

theorem hull_compact [FiniteDimensional ℝ E] (h : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let d := Module.finrank ℝ E + 1
  have he : convexHull ℝ S = ⋃ m ≤ d, mixtures S m := by
    ext x
    constructor
    · intro hx
      obtain ⟨κ,hκ,p,b,hp,ha,hb,h₁,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin κ).symm
      refine mem_iUnion₂.mpr ⟨Fintype.card κ,
        ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),
        (p ∘ e,b ∘ e),⟨fun i => hp (mem_range_self (e i)),⟨?_,?_⟩⟩,?_⟩
      · intro i
        exact ⟨(hb _).le,(Finset.single_le_sum (f := b) (fun j _ => (hb j).le)
          (Finset.mem_univ (e i))).trans_eq h₁⟩
      · exact (e.sum_comp b).trans h₁
      exact (e.sum_comp (fun i => b i • p i)).trans he
    intro hx
    obtain ⟨m,_,⟨p,b⟩,⟨hp,hb,h₁⟩,rfl⟩ := mem_iUnion₂.mp hx
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => (hb i).1) h₁
      (fun i _ => subset_convexHull ℝ _ (hp i))
  rw [he]
  exact (finite_le_nat d).isCompact_biUnion fun m _ => compact_mixtures h m

def normal (S : Set E) := (PointedCone.hull ℝ S).lineal

theorem outside {T : Set E} (ht : T ⊆ S) (hn : ∀ g ∈ T, g ∉ normal S) :
    Disjoint (normal S : Set E) (convexHull ℝ T) := by
  let C := PointedCone.hull ℝ S
  have hc := (PointedCone.IsFaceOf.lineal C).isExtreme.convex_sdiff C.convex
  have ha : convexHull ℝ T ⊆ (C : Set E) \ (normal S : Set E) := convexHull_min (s := T) (fun g hg => ⟨PointedCone.subset_hull (ht hg),hn _ hg⟩) hc
  exact disjoint_left.mpr fun _ hx hy => (ha hy).2 hx

theorem negative {v : E} (hv : v ∈ normal S) (he : v ≠ 0) :
    ∃ g ∈ S, g ∈ normal S ∧ ⟪g,v⟫ < 0 := by
  by_contra! h
  let C := PointedCone.hull ℝ S
  have hF := PointedCone.IsFaceOf.lineal C
  have hn (x : E) (hx : x ∈ C) : x ∈ normal S → 0 ≤ ⟪x,v⟫ := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y hx hy ix iy =>
      intro hxy
      rw [inner_add_left]
      exact add_nonneg (ix (hF.mem_of_add_mem_left hx hy hxy)) (iy (hF.mem_of_add_mem_right hx hy hxy))
    | smul a x hx ix =>
      intro hs
      change (a.val:ℝ) • x ∈ normal S at hs
      change 0 ≤ ⟪(a.val:ℝ) • x,v⟫
      rw [real_inner_smul_left]
      rcases a.property.eq_or_lt with h0|hp
      · rw [← h0,zero_mul]
      have hm := (normal S).smul_mem (a.val:ℝ)⁻¹ hs
      rw [inv_smul_smul₀ hp.ne'] at hm
      exact mul_nonneg hp.le (ix hm)
  have h' := hn (-v) ((normal S).neg_mem hv |>.1) ((normal S).neg_mem hv)
  rw [inner_neg_left,real_inner_self_eq_norm_sq] at h'
  exact (neg_nonneg.mp h').not_gt (sq_pos_of_pos (norm_pos_iff.mpr he))

end UniqueCFT.Rigidity.Velocity.Face
end
