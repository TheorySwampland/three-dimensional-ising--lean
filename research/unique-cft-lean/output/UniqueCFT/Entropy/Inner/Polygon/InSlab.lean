module

public import UniqueCFT.Entropy.Inner.Polygon.LongWing
public import UniqueCFT.Entropy.Inner.Polygon.Elongation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A convex body with a complete rectangular middle has a finite
extension gap dominated by the gap of full rectangular wings. The
side pieces of the body are absorbed into the conditioning. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

open UniqueCFT.Geometry.Polygon

/-- A region with two caps of thickness at most d around a complete
strip. The interior and exterior strips have the same vertical extent. -/
structure InSlab (A : Set ℂ) (c q a b d : ℝ) : Prop where
  core : slab c q a b ⊆ A
  outer : A ⊆ slab c q (a-d) (b+d)

variable {A : Set ℂ} {S : Finset Site → ℝ} {c q a b d u v : ℝ}

namespace InSlab

theorem extend_outer (h : InSlab A c q a b d) (u v : ℝ) :
    extend A (-u) v ⊆ slab c q (a-(u+d)) (b+(v+d)) := by
  rintro z ⟨t,ht,hz⟩
  have he := h.outer hz
  rw [mem_slab,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at he
  exact ⟨he.1,he.2.1,by linarith only [ht.1,he.2.2.1],by linarith only [ht.2,he.2.2.2]⟩

theorem left (h : InSlab A c q a b d) (hc : Convex ℝ A) (hab : a < b)
    (hu : 0 ≤ u) (y : ℝ) : extend A (-u) 0 ∩ slab c q a y ⊆ A := by
  rintro z ⟨hz,h₁,h₂,h₃,_⟩
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hab h₃)
  have hv := sub_nonneg.mpr (lt_min_iff.mp hx').2.le
  have he : z ∈ extend A 0 (z.re-x) := by
    refine ⟨_,⟨hv,le_rfl⟩,h.core ?_⟩
    rw [mem_slab,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
      sub_sub_cancel]
    exact ⟨h₁,h₂,hx,(lt_min_iff.mp hx').1⟩
  have hh : z ∈ extend A (-u) 0 ∩ extend A 0 (z.re-x) := ⟨hz,he⟩
  rwa [extend_inter hc (neg_nonpos.mpr hu) le_rfl hv,extend_zero] at hh

theorem right (h : InSlab A c q a b d) (hc : Convex ℝ A) (hab : a < b)
    (hv : 0 ≤ v) (x : ℝ) : extend A 0 v ∩ slab c q x b ⊆ A := by
  rintro z ⟨hz,h₁,h₂,_,h₃⟩
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hab h₃)
  have hu := sub_nonpos.mpr (max_lt_iff.mp hy).2.le
  have he : z ∈ extend A (z.re-y) 0 := by
    refine ⟨_,⟨le_rfl,hu⟩,h.core ?_⟩
    rw [mem_slab,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
      sub_sub_cancel]
    exact ⟨h₁,h₂,(max_lt_iff.mp hy).1,hy'⟩
  have hh : z ∈ extend A (z.re-y) 0 ∩ extend A 0 v := ⟨he,hz⟩
  rwa [extend_inter hc hu le_rfl hv,extend_zero] at hh

theorem extensionGap_le (h : InSlab A c q a b d) (hs : Submodular S)
    (ht : TranslationInvariant S) (hw : Window A) (ho : IsOpen A) (hc : Convex ℝ A)
    (hab : a < b) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    extensionGap S A u v ≤ stripWing S q (b-a) (u+d) (v+d) := by
  have ha := sub_le_self a (add_nonneg hu hd)
  have hb := le_add_of_nonneg_right (a := b) (add_nonneg hv hd)
  have he := slab_gap ht ha hab hb c q
  rw [sub_sub_cancel,add_sub_cancel_left] at he
  have hp : extend A (-u) 0 ∪ extend A 0 v ⊆
      slab c q (a-(u+d)) b ∪ slab c q a (b+(v+d)) := by
    rw [extend_union (neg_nonpos.mpr hu) le_rfl hv,slab_union ha hab hb]
    exact h.extend_outer u v
  have hL := subset_extend (neg_nonpos.mpr hu) le_rfl A
  have hR := subset_extend le_rfl hv A
  have hi := wingGap_le hs (window_slab _ _ _ _) (window_slab _ _ _ _)
    (window_extend hw ho (-u) 0) (window_extend hw ho 0 v)
    (subset_union_left.trans hp) (subset_union_right.trans hp)
    ((h.left hc hab hu _).trans hR) ((h.right hc hab hv _).trans hL)
    (by rw [slab_inter ha hb]; exact h.core.trans hL)
  refine le_trans ?_ (hi.trans_eq he)
  rw [wingGap,extend_inter hc (neg_nonpos.mpr hu) le_rfl hv,extend_zero,
    extend_union (neg_nonpos.mpr hu) le_rfl hv,average_extend ht hw ho (-u),
    average_extend ht hw ho (-u),sub_neg_eq_add,sub_neg_eq_add,zero_add,
    extensionGap,elongated_zero]
  exact le_of_eq (by unfold elongated; ring)

end InSlab


end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
