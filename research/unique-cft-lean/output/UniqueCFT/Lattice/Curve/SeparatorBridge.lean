module

public import UniqueCFT.Lattice.Curve.SeparatorPrice
import Mathlib.Tactic.Linarith

/-! Closing the geometric bridge bound. A single allowed
radius is chosen after all crossings are fixed. No boundedness of
the opposite exterior and no regularity of the prior are required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

namespace Channel

variable (g : S.Channel r)

theorem price_prior :
    ∀ᶠ n in atTop, (g.gate n).separated P
      ((g.gate n).restore false ∪ (g.gate n).joint ∪ (g.gate n).restore true) := by
  have ht := S.tents_compact r
  have hs := union_subset (union_subset (g.restore_sub false) g.toScale.stone_bound)
    (g.restore_sub true)
  filter_upwards [g.price (ht.isBounded.subset hs)
    (g.toScale.prior_gap.symm.mono_left (closure_minimal hs ht.isClosed))] with n hn
  rw [g.joint,g.restore,g.restore]
  exact .inr hn

theorem cuts (hb : Bornology.IsBounded B) (hu : Bornology.IsBounded U) :
    ∀ᶠ n in atTop, (g.gate n).Cuts P := by
  filter_upwards [eventually_all.mpr g.price_guard,eventually_all.mpr g.price_cut,
    eventually_all.mpr (g.price_far hb hu),g.price_prior,eventually_all.mpr g.price_block]
    with n hs hc hf hp hg
  refine ⟨g.wings,?_,?_,g.shields,fun _ _ h => h.1,fun _ _ h => h.1,?_,hc,?_,hp,?_,?_,?_,?_⟩
  · intro i
    rw [g.joint]
    exact disjoint_left.mpr fun _ hz => hz.2.1
  · intro i
    rw [g.joint]
    exact fun _ hz => hz.2
  · intro i
    rw [g.joint]
    exact hs i
  · intro i
    rw [g.joint]
    exact hf i
  · rw [g.joint]
    exact g.toScale.prior_gap.mono subset_closure g.toScale.stone_bound
  · intro i
    rw [g.restore,g.ends]
    exact union_subset (g.retained i)
      ((subset_closure.trans (g.shield_inside i)).trans subset_union_left)
  · rw [g.ends,g.ends]
    exact g.toScale.pads_disjoint
  exact fun k hk => hg ⟨k,hk⟩

theorem opens (hb : Bornology.IsBounded B) (hp : Disjoint P (U ∪ B ∪ V))
    (hl : Disjoint U B) (hr : Disjoint V B) :
    ∀ᶠ n in atTop, (g.gate n).Opens P B U V := by
  filter_upwards [g.price_off (hb.subset g.hole_sub) g.away] with n hn
  refine ⟨hp,hl,hr,g.hole_sub,.inl hn,?_,?_,?_,?_⟩
  · exact fun z hz => .inl ⟨.inl (.inl hz),
      fun hj => disjoint_left.mp hl hz (g.toScale.stone_subset hj),S.positive z (subset_closure hz)⟩
  · exact fun z hz => .inl ⟨.inl (.inr hz),
      fun hj => disjoint_left.mp hr hz (g.toScale.stone_subset hj),
      neg_pos.mpr (S.negative z (subset_closure hz))⟩
  · rw [g.joint]
    exact fun _ hz => .inl ⟨g.toScale.stone_subset hz,fun h => h.2 hz⟩
  rw [g.joint]
  exact g.remainder.trans subset_union_left

end Channel

theorem bridge {allowed : ℝ → Prop} (S : Separator P B U V) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hu : Bornology.IsBounded U)
    (hp : Disjoint P (U ∪ B ∪ V)) (hl : Disjoint U B) (hr : Disjoint V B)
    (ha : ∃ᶠ t in 𝓝[>] (0:ℝ), allowed t) :
    ∃ w, Bridge allowed w P B U V := by
  obtain ⟨r,har,⟨h⟩⟩ := (ha.and_eventually S.scale_eventually).exists
  obtain ⟨g⟩ := h.channel ho
  obtain ⟨n,hc,he⟩ := ((g.cuts hb hu).and (g.opens hb hp hl hr)).exists
  refine ⟨_,.split (w := 1) (g.gate n) hc he (S.edge_cover r) ?_⟩
  intro k hk
  change k < S.count at hk
  simp only [Channel.gate,extend,dite_eq_left hk]
  exact S.terminal g.pos har ⟨k,hk⟩

end UniqueCFT.Entropy.Sweep.Curve.Separator
end
