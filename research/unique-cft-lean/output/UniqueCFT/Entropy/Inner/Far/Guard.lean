module

public import UniqueCFT.Entropy.Inner.Far.Barrier
import Mathlib.Tactic.Linarith

/-! The recording guard is a small open neighborhood of each through
cut, taken outside its own wing. Every such guard stays on the same
side of the cut and strictly within the tangent arm's height range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid

open Set Metric

variable {g : Column} (h : g.Valid) {r : ℝ} {i j a : Bool} {z w y : ℂ}
include h

theorem strip_clear (hr : r ∈ Icc g.N (2*g.N)) (hw : w ∈ g.stripBand r a i j)
    (hd : dist z w < g.rad j/1000) : z ∈ g.side a ∧ z ∉ g.J r := by
  have hl := h.rad_pos j
  have hh := (h.rad_bounds j).2
  have hx := hw.2.1.1
  have hy := abs_le.mp hw.2.1.2
  have ht := hw.2.2
  have hu := abs_le.mp (g.u_dist i z w)
  have hv := abs_le.mp (g.v_dist r i j z w)
  refine ⟨h.same_side hw.1.1 (h.close_level hr hw.2.1)
    (show g.u i w ≤ g.N/2 by linarith only [hx,hh,h.scale]) ?_,
    h.free_of_disk hr (show g.u i z ≤ g.N/10 by linarith only [hx,hh,hu.2,hd,h.scale])
      (show |g.v r i j z| ≤ g.N/10 from abs_le.mpr
        ⟨by linarith only [hy.1,hh,hv.1,hd,h.scale],by linarith only [hy.2,hh,hv.2,hd,h.scale]⟩)
      (by linarith only [ht,hu.1,hd,hl])⟩
  rw [dist_comm]
  linarith only [hd,ht,hl]

theorem strip_guard (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hw : w ∈ g.stripBand r a i j) (hd : dist z w < g.rad j/1000000) :
    g.u i z ≤ 3*g.rad j/2 ∧ g.v r i j z ∈ Ioo 0 (2*g.rad j) := by
  have hl := h.rad_pos j
  have hx := hw.2.1.1
  have hy := (abs_le.mp hw.2.1.2).2
  have ht := hw.2.2
  have hu := (abs_le.mp (g.u_dist i z w)).2
  have hv := abs_le.mp (g.v_dist r i j z w)
  have hh := (h.active_depth hr hφ i j hw.1.2.1 (h.close_level hr hw.2.1)
    (by linarith only [hx,hl])).2 (by linarith only [hl,ht])
  exact ⟨by linarith only [hu,hd,hx,hl],by linarith only [hv.1,hd,hh,hl],
    by linarith only [hv.2,hd,hy,hl]⟩

theorem guard_side (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.guard r a) :
    z ∈ g.side a ∧ z ∉ g.J r := by
  obtain ⟨_,i,j,w,hw,hd⟩ := hz
  exact h.strip_clear hr hw (by linarith only [hd,h.rad_pos j])

theorem guard_exterior (hr : r ∈ Icc g.N (2*g.N)) (a : Bool) :
    g.guard r a ⊆ (g.wing r true ∪ g.wing r false ∪ g.J r)ᶜ := by
  intro z hz
  have hh := h.guard_side hr hz
  have hm : z ∉ g.wing r (!a) := fun hw => disjoint_left.mp (g.side_disjoint a) hh.1 hw.1
  have hx := hz.1
  cases a
  · exact fun he => he.elim (fun ht => ht.elim hm hx) hh.2
  · exact fun he => he.elim (fun ht => ht.elim hx hm) hh.2

theorem guards_disjoint (hr : r ∈ Icc g.N (2*g.N)) :
    Disjoint (g.guard r true) (g.guard r false) :=
  disjoint_left.mpr fun _ hz hw =>
    disjoint_left.mp (g.side_disjoint true) (h.guard_side hr hz).1 (h.guard_side hr hw).1

theorem band_distance (hw : w ∈ g.stripBand r a i j) (hd : dist z w < g.rad j/1000000) :
    ‖z - g.tip r i j‖ ≤ 3*g.rad j := by
  have ht := (g.tip_distance r i j w).trans (add_le_add hw.2.1.1 hw.2.1.2)
  rw [← dist_eq_norm] at ht ⊢
  linarith only [dist_triangle z w (g.tip r i j),ht,hd,h.rad_pos j]

theorem guard_fee (hr : r ∈ Icc g.N (2*g.N)) (a : Bool) :
    g.fee r (g.guard r a) (g.wing r (!a) ∪ g.J r) := by
  rintro z ⟨_,i,j,w,hw,hd⟩
  have hh := h.band_distance hw hd
  have hl := h.rad_pos j
  refine ⟨g.tip r i j,g.tip_mem _ _ _,
    by linarith only [hh,(h.rad_bounds j).2,h.scale,h.order_end,h.far_end],?_⟩
  intro y hy
  have hu : g.rad j/1000000 ≤ dist z y := by
    apply le_of_not_gt
    intro he
    have hd' : dist y w < g.rad j/1000 := by
      linarith only [dist_triangle_left y w z,hd,he,hl]
    have ha := h.strip_clear hr hw hd'
    exact hy.elim (fun h' => disjoint_left.mp (g.side_disjoint a) ha.1 h'.1) ha.2
  exact max_le (by linarith only [hu,(h.rad_bounds j).1,hl]) (by linarith only [hu,hh,hl])

theorem band_fee (r : ℝ) (a i : Bool) :
    g.fee r (g.band r a i) (g.guard r a ∪ g.wing r a)ᶜ := by
  rintro z ⟨j,hz⟩
  have hl := h.rad_pos j
  have hd := h.band_distance hz (z := z) (by rw [dist_self]; linarith only [hl])
  refine ⟨g.tip r i j,g.tip_mem _ _ _,
    by linarith only [hd,(h.rad_bounds j).2,h.scale,h.order_end,h.far_end],?_⟩
  intro w hw
  have hu : g.rad j/1000000 ≤ dist z w := by
    rw [dist_comm]
    exact le_of_not_gt fun he => hw (Or.inl ⟨fun h' => hw (Or.inr h'),i,j,z,hz,he⟩)
  exact max_le (by linarith only [hu,(h.rad_bounds j).1,hl]) (by linarith only [hu,hd,hl])

end UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid
end
