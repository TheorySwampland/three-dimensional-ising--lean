module

public import UniqueCFT.Lattice.Curve.SeparatorGate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! A common distance threshold and enclosing radius can be
chosen for all comparisons. The exterior wing need not be bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

namespace Channel

variable (g : S.Channel r) {A D : Set ℂ}

theorem price_off (ha : Bornology.IsBounded A)
    (hd : Disjoint (closure A) (closure (D \ S.seam))) :
    ∀ᶠ n in atTop, (g.gate n).apart A D := by
  have hi : closure A ⊆ (closure (D \ S.seam))ᶜ := disjoint_left.mp hd
  obtain ⟨d,hd',hs⟩ := ha.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hi
  obtain ⟨R,hR⟩ := ha.exists_norm_le
  obtain ⟨m,hm⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop m,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd'] with n hn hk
  intro x hx _
  refine ⟨(hR x hx).trans (hm.trans ((Nat.cast_le.mpr hn).trans
    (le_add_of_nonneg_right zero_le_one))),?_⟩
  intro y hy he
  apply hk.le.trans
  exact le_of_not_gt fun hh => hs (mem_thickening_iff.mpr ⟨x,subset_closure hx,
    (dist_comm y x).trans_lt hh⟩) (subset_closure ⟨hy,fun h => he (.inl h)⟩)

theorem price (ha : Bornology.IsBounded A) (hd : Disjoint (closure A) (closure D)) :
    ∀ᶠ n in atTop, (g.gate n).apart A D :=
  g.price_off ha (hd.mono_right (closure_mono sdiff_subset))

theorem price_far (hb : Bornology.IsBounded B) (hu : Bornology.IsBounded U) (b : Bool) :
    ∀ᶠ n in atTop, (g.gate n).separated (g.wing b \ g.keep b)
      ((g.keep b \ g.cut b) ∪ g.wing (!b) ∪ S.allStones r) := by
  have hf := g.wing_bounded hb hu
  cases b
  · exact (g.price (hf.subset sdiff_subset) (g.far_gap false)).mono fun _ h => .inl h
  have hk := (S.tents_compact r).isBounded.subset (g.keep_sub true)
  have ha : Bornology.IsBounded ((g.keep true \ g.cut true) ∪ g.wing false ∪ S.allStones r) :=
    ((hk.subset sdiff_subset).union hf).union (hb.subset g.toScale.stone_subset)
  exact (g.price ha (g.far_gap true).symm).mono fun _ h => .inr h

theorem price_guard (b : Bool) :
    ∀ᶠ n in atTop, (g.gate n).separated (g.shield b) (g.wing (!b) ∪ S.allStones r) :=
  (g.price ((S.tents_compact r).isBounded.subset (g.shield_sub b))
    (g.shield_gap b)).mono fun _ h => .inl h

theorem price_cut (b : Bool) :
    ∀ᶠ n in atTop, (g.gate n).separated (g.cut b) (g.shield b ∪ g.wing b)ᶜ :=
  (g.price ((S.tents_compact r).isBounded.subset (sdiff_subset.trans (g.keep_sub b)))
    (g.cut_gap b)).mono fun _ h => .inl h

theorem price_block (i : Fin S.count) :
    ∀ᶠ n in atTop, (g.gate n).separated ((g.gate n).group i.val) ((g.gate n).before i.val) := by
  have ha : Bornology.IsBounded (S.block r i) :=
    isBounded_closedBall.subset (show S.block r i ⊆ closedBall (S.p i) (4*r) from
      fun _ h => mem_closedBall.mpr (block_bounds g.pos h).le)
  filter_upwards [g.price ha (g.block_gap 0 i)] with n hn
  rw [g.group]
  exact .inl hn

end Channel

end UniqueCFT.Entropy.Sweep.Curve.Separator
end
