module

public import UniqueCFT.Entropy.Inner.Far.Branch
import Mathlib.Tactic.Linarith

/-! The four complete two-arm groups are mutually separated. The
endpoint radii need not be comparable to each other. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Metric

variable {g : Column} {r : ℝ} {i j k l a : Bool} {z w : ℂ}

theorem group_pair (g : Column) (r : ℝ) (i : Bool) :
    g.pair r true i ∪ (g.disk r i true ∪ g.disk r i false) ∪ g.pair r false i =
      g.group r i true ∪ g.group r i false := by
  unfold pair group
  ac_rfl

theorem mem_fan (hz : z ∈ g.fan r a) : ∃ i j, z ∈ g.branch r a i j := by
  rcases hz with ((hh|hh)|hh|hh)
  · exact ⟨false,true,hh⟩
  · exact ⟨false,false,hh⟩
  · exact ⟨true,true,hh⟩
  exact ⟨true,false,hh⟩

namespace Valid
variable (h : g.Valid)
include h

theorem group_sweep (r : ℝ) (i j : Bool) :
    g.group r i j ⊆ g.sweep r i j (-(2*g.rad j)) (2*g.rad j) := by
  let d := g.rad j
  have hd := mul_nonneg zero_le_two (h.rad_pos j).le
  have ha (a : Bool) : g.branch r a i j ⊆ g.sweep r i j (-(2*d)) (2*d) := by
    intro z hz
    unfold branch at hz
    split at hz
    · exact tube_mono (neg_nonpos.mpr hd) le_rfl _ hz.1
    exact tube_mono le_rfl hd _ hz.1
  refine union_subset (union_subset (ha _) ?_) (ha _)
  rw [← g.sweep_zero]
  exact fun _ hz => tube_mono (neg_nonpos.mpr hd) hd _ hz

theorem group_bounds (hz : z ∈ g.group r i j) :
    g.u i z ≤ 3*g.rad j ∧ |g.v r i j z| ≤ 2*g.rad j := by
  have hh := h.group_sweep r i j hz
  change z - g.center r i j ∈ tube (g.rad j) (-(2*g.rad j)) (2*g.rad j) at hh
  have hc := chord_le hh.1
  have ht := hh.1
  rw [g.y_center,abs_lt] at ht
  rw [g.u_abs,← g.x_center r i j z]
  have he := h.rad_pos j
  exact ⟨abs_le.mpr ⟨by linarith only [hc,hh.2.1],by linarith only [hc,hh.2.2]⟩,
    abs_le.mpr ⟨by linarith only [he,ht.1],by linarith only [ht.2]⟩⟩

theorem group_center (hz : z ∈ g.group r i j) :
    ‖z - g.tip r i j‖ ≤ 5*g.rad j := by
  obtain ⟨hu,hv⟩ := h.group_bounds hz
  linarith only [g.tip_distance r i j z,hu,hv]

theorem groups_apart (hr : r ∈ Icc g.N (2*g.N))
    (hz : z ∈ g.group r i j) (hw : w ∈ g.group r k l) (he : i ≠ k ∨ j ≠ l) :
    g.N/20 ≤ dist z w := by
  apply le_of_not_gt
  intro hd
  obtain ⟨hu,hv⟩ := h.group_bounds hz
  obtain ⟨hu',hv'⟩ := h.group_bounds hw
  have hx := (h.rad_bounds j).2
  have hy := (h.rad_bounds l).2
  have hc := abs_le.mp (g.v_dist r k l z w)
  obtain ⟨hi,hj⟩ := h.different_tip hr
    (show g.u i z ≤ g.N/10 by linarith only [hu,hx,h.scale])
    (show |g.v r i j z| ≤ g.N/10 by linarith only [hv,hx,h.scale])
    (show g.u k z ≤ g.N/10 by
      linarith only [hu',hy,hd,h.scale,(abs_le.mp (g.u_dist k z w)).2])
    (show |g.v r k l z| ≤ g.N/10 from abs_le.mpr
      ⟨by linarith only [hc.1,hd,(abs_le.mp hv').1,hy,h.scale],
       by linarith only [hc.2,hd,(abs_le.mp hv').2,hy,h.scale]⟩)
  exact he.elim (fun hn => hn hi) (fun hn => hn hj)

theorem fan_disjoint (hr : r ∈ Icc g.N (2*g.N)) :
    Disjoint (g.fan r true) (g.fan r false) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨i,j,hz⟩ := mem_fan hz
  obtain ⟨k,l,hw⟩ := mem_fan hw
  by_cases he : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := he
    exact disjoint_left.mp (g.branch_disjoint r i j) hz hw
  have ht := h.groups_apart hr (g.branch_group _ _ _ _ hz)
    (g.branch_group _ _ _ _ hw) (not_and_or.mp he)
  rw [dist_self] at ht
  linarith only [ht,h.scale]

theorem group_fee {Q : Set ℂ} (hr : r ∈ Icc g.N (2*g.N)) (i j : Bool)
    (he : ∀ w ∈ Q, ∃ k l, w ∈ g.group r k l ∧ (i ≠ k ∨ j ≠ l)) :
    g.fee r (g.group r i j) Q := by
  intro z hz
  have hh := h.group_center hz
  have ht := (h.rad_bounds j).2
  refine ⟨g.tip r i j,g.tip_mem _ _ _,
    by linarith only [hh,ht,h.far_end,h.order_end,h.scale],?_⟩
  intro w hw
  obtain ⟨k,l,hw,hd⟩ := he w hw
  have hu := h.groups_apart hr hz hw hd
  exact max_le (by linarith only [hu,h.depth_le,h.scale]) (by linarith only [hh,ht,hu,h.scale])

theorem vertical_fee (hr : r ∈ Icc g.N (2*g.N)) (i : Bool) :
    g.fee r (g.group r i true) (g.group r i false) :=
  h.group_fee hr _ _ fun _ hw => ⟨_,_,hw,Or.inr (by decide)⟩

theorem horizontal_fee (hr : r ∈ Icc g.N (2*g.N)) :
    g.fee r (g.group r false true ∪ g.group r false false)
      (g.group r true true ∪ g.group r true false) := by
  have hu (j : Bool) := h.group_fee (Q := g.group r true true ∪ g.group r true false)
    hr false j (fun _ hw => hw.elim (fun hw' => ⟨_,_,hw',Or.inl (by decide)⟩)
      (fun hw' => ⟨_,_,hw',Or.inl (by decide)⟩))
  exact Sweep.Column.Proximity.union_left (hu true) (hu false)

theorem hole_fee (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) :
    g.fee r (g.Hole r) (g.U r ∪ g.B r)ᶜ := by
  have hu (i : Bool) : g.fee r (g.slot r i) (g.B r)ᶜ := by
    apply (h.slot_proximity hr hφ i).relax _ le_rfl le_rfl le_rfl
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> exact g.tip_mem _ _ _
  exact (Sweep.Column.Proximity.union_left (hu false) (hu true)).mono
    sdiff_subset (compl_subset_compl.mpr subset_union_right)

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
