module

public import UniqueCFT.Entropy.Inner.Polygon.StripWing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Once the conditioning contains a full disk, the price of a long
wing is bounded by a single straight excess. This reduces the general
strip estimate to two finite wings of comparable lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology



/-- Uniform two-wing estimate needed only on bounded rectangles. -/
def FiniteRectangle (S : Finset Site → ℝ) (C : ℝ) : Prop :=
  ∀ q, 0 < q → ∀ l ∈ Icc q (2*q), ∀ a ∈ Icc 0 (4*q), ∀ b ∈ Icc 0 (4*q),
    stripWing S q l a b ≤ C * (1 + excess S (q/100) (1000*(q/100)))

/-- Total price of the finite pair and one long-arm continuation. -/
def rectangleCost (S : Finset Site → ℝ) (C q : ℝ) :=
  C * (1 + excess S (q/100) (1000*(q/100))) + excess S q (8*q)

variable {S : Finset Site → ℝ} {q l u v C : ℝ}

theorem tube_gap (ht : TranslationInvariant S) (q : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    wingGap S (tube q (-u) 0) (tube q 0 v) = contact S q u v := by
  rw [wingGap,tube_union (neg_nonpos.mpr hu) le_rfl hv,
    tube_inter (neg_nonpos.mpr hu) hv,contact_eq_cost ht q hu hv]
  simp only [average_tube_eq_cost ht,sub_neg_eq_add,zero_add,sub_zero,cost_zero,add_comm v u]

theorem stripWing_disk (h : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hq : 0 < q) (hl : 2*q ≤ l)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : l + u ≤ 9*q) :
    stripWing S q l u v ≤ excess S q (8*q) := by
  have hL : 0 ≤ 8*q := by linarith only [hq]
  have hR : 0 ≤ q+v := by linarith only [hq,hv]
  have hu' : q-l-u ≤ q-l := sub_le_self _ hu
  have hv' := le_add_of_nonneg_right (a := q) hv
  have hs := slab_gap ht hu' (by linarith only [hl,hq] : q-l < q) hv' 0 q
  rw [slab_zero,slab_zero,sub_sub_cancel,sub_sub_cancel,add_sub_cancel_left] at hs
  rw [← hs]
  refine le_trans ?_ (contact_le_excess h ht hp q hL hR)
  rw [← tube_gap ht q hL hR]
  refine wingGap_le h (window_tube _ _ _) (window_tube _ _ _)
    (window_strip _ _ _) (window_strip _ _ _) ?_ ?_ ?_ ?_ ?_
  · rw [tube_union (neg_nonpos.mpr hL) le_rfl hR]
    refine Subset.trans ?_ (strip_subset_tube _ _ _)
    rintro z ⟨hy,hx,hx'⟩
    exact ⟨hy,by linarith only [hw,hx],hx'.trans_le hv'⟩
  · rw [tube_union (neg_nonpos.mpr hL) le_rfl hR]
    refine Subset.trans ?_ (strip_subset_tube _ _ _)
    rintro z ⟨hy,hx,hx'⟩
    exact ⟨hy,by linarith only [hw,hx,hu],hx'⟩
  · rintro z ⟨⟨hy,_,hr⟩,⟨_,ha,_⟩⟩
    exact ⟨hy,by linarith only [hl,ha,chord_le hy],hr.trans_le hv'⟩
  · rintro z ⟨⟨hy,ha,_⟩,⟨_,_,hr⟩⟩
    exact ⟨hy,hu'.trans_lt ha,by linarith only [hr,chord_le hy]⟩
  · rw [tube_inter (neg_nonpos.mpr hL) hR]
    rintro z ⟨hy,ha,hb⟩
    exact ⟨hy,by linarith only [hl,ha,hu,chord_le hy],by linarith only [hb,chord_le hy]⟩

theorem FiniteRectangle.long (hf : FiniteRectangle S C)
    (h : Submodular S) (ht : TranslationInvariant S) (hp : ∀ s, 0 ≤ S s)
    (hq : 0 < q) (hl : l ∈ Icc q (2*q)) (hu : u ∈ Icc 0 (4*q))
    (hv : 0 ≤ v) : stripWing S q l u v ≤ rectangleCost S C q := by
  rcases le_total v (2*q) with hv' | hv'
  · exact (hf q hq l hl u hu v ⟨hv,by linarith only [hv',hq]⟩).trans
      (le_add_of_nonneg_right (excess_nonneg h ht hp _ (by linarith only [hq])))
  · have he := stripWing_split S q l u (2*q) (v-2*q)
    rw [add_sub_cancel] at he
    rw [he]
    exact add_le_add (hf q hq l hl u hu (2*q) ⟨by linarith only [hq],by linarith only [hq]⟩)
      (stripWing_disk h ht hp hq (by linarith only [hl.1,hq]) hu.1 (sub_nonneg.mpr hv')
        (by linarith only [hl.2,hu.2,hq]))


end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
