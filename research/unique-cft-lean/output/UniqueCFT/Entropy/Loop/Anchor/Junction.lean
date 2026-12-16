module

public import UniqueCFT.Entropy.Loop.Anchor.Plate
import Mathlib.Tactic.Linarith

/-! The central swept layer shares two fixed pins. The strict guard
on the extension is provided by the curvature of the circular side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set

variable (g : Bend) {z : ℂ}

theorem plate_left (hz : z ∈ g.plate) (hx : z.re ≤ 0) :
    dist z (pole (g.T/8)) < g.T/8 := by
  rcases hz.2 with h|h|h
  · exact h.2
  · exact (g.wide.not_ge (h.1.trans hx)).elim
  exact (h.1.1.not_ge hx).elim

theorem plate_right (hz : z ∈ g.plate) (hx : g.X ≤ z.re) :
    7*g.T/8 ≤ dist (g.rev z) (pole (7*g.T/8)) := by
  rcases hz.2 with h|h|h
  · exact (g.wide.not_ge (hx.trans h.1)).elim
  · exact h.2
  exact (h.1.2.not_ge hx).elim

theorem plate_clock (hz : z ∈ g.plate) (hc : z ∈ g.core) : g.clock z < g.T/8 := by
  rcases hz.2 with h|h|h
  · exact (hc.1.1.not_ge h.1).elim
  · exact (hc.1.2.not_ge h.1).elim
  exact h.2.resolve_left hc.2.1.not_ge

theorem plate_disjoint : Disjoint g.plate (g.flip g.plate) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  change g.rev z ∈ g.plate at hw
  have ht : 0 < g.T/8 := by linarith only [g.total]
  have hh : g.T/8 ≤ 7*g.T/8 := by linarith only [g.total]
  rcases le_or_gt z.re 0 with hx|hx
  · have he := g.plate_right hw (by change g.X ≤ g.X-z.re; linarith only [hx])
    rw [Layout.rev_rev] at he
    exact he.not_gt (pole_mono ht (g.plate_left hz hx) hh)
  rcases le_or_gt g.X z.re with hr|hr
  · exact (g.plate_right hz hr).not_gt (pole_mono ht (g.plate_left hw (sub_nonpos.mpr hr)) hh)
  have hc : z ∈ g.core := ⟨⟨hx,hr⟩,
    by have hv : -g.Y-z.im < 0 := hw.1.2.2.2; linarith only [hv],hz.1.2.2.2⟩
  have he := g.plate_clock hw (g.rev_core hc)
  rw [g.clock_rev hc] at he
  linarith only [he,g.plate_clock hz hc,g.total]

theorem central_box (hx : z.re ∈ Ioo 0 g.X) (hy : z.im ∈ Ioo (-2*g.d) 0) :
    z ∈ g.box :=
  ⟨by linarith only [hx.1,g.radius],by linarith only [hx.2,g.radius],hy⟩

theorem middle (hx : 0 < z.re) (hx' : z.re < g.X)
    (hy : -g.Y/2 ≤ z.im) (hy' : z.im ≤ g.d/2) :
    z ∈ g.active ∪ g.plate ∪ g.flip g.plate := by
  have hw : (g.rev z).re ∈ Ioo 0 g.X := ⟨sub_pos.mpr hx',sub_lt_self _ hx⟩
  have hu : (g.rev z).im ∈ Ioo (-2*g.d) 0 := by
    change -g.Y-z.im ∈ _
    exact ⟨by linarith only [hy',g.short,g.radius],by linarith only [hy,g.high]⟩
  rcases le_or_gt 0 z.im with he|he
  · exact Or.inr ⟨g.central_box hw hu,Or.inr (Or.inr ⟨hw,Or.inl (sub_le_self _ he)⟩)⟩
  have hc : z ∈ g.core := ⟨⟨hx,hx'⟩,by linarith only [hy,g.high],he⟩
  rcases lt_or_ge (g.clock z) (g.T/8) with hb|hb
  · exact Or.inl (Or.inr ⟨g.central_box hc.1 ⟨by linarith only [hy,g.short,g.radius],he⟩,
      Or.inr (Or.inr ⟨hc.1,Or.inr hb⟩)⟩)
  rcases le_or_gt (g.clock z) (7*g.T/8) with ha|ha
  · exact Or.inl (Or.inl ⟨hc,hb,ha⟩)
  exact Or.inr ⟨g.central_box hw hu,Or.inr (Or.inr ⟨hw,Or.inr (by
    rw [g.clock_rev hc]; linarith only [ha])⟩)⟩

theorem outer (hx : -11*g.d/2 ≤ z.re) (hx' : z.re ≤ 0)
    (hy : -g.Y < z.im) (hy' : z.im ≤ g.d/2) (he : 7*g.T/8 ≤ dist z (pole (7*g.T/8))) :
    z ∈ g.flip g.plate := by
  have hm : g.X ≤ g.X - z.re := by linarith only [hx']
  refine ⟨⟨?_,?_,?_,sub_neg.mpr hy⟩,Or.inr (Or.inl ⟨hm,?_⟩)⟩
  · change -4*g.d ≤ g.X-z.re
    linarith only [hm,g.wide,g.radius]
  · change g.X - z.re ≤ _
    linarith only [hx,g.radius]
  · change _ < -g.Y-z.im
    linarith only [hy',g.short,g.radius]
  rwa [Layout.rev_rev]

theorem guard_dist (hx : z.re ≤ -9*g.d/2) (hy : -2*g.δ < z.im) :
    7*g.T/8 ≤ dist z (pole (7*g.T/8)) := by
  apply le_of_sq_le_sq _ dist_nonneg
  have h₁ := mul_lt_mul_of_pos_left hy g.total
  have h₂ := sq_le_sq' (a := 2*g.d) (b := -z.re)
    (by linarith only [hx,g.radius]) (by linarith only [hx,g.radius])
  linarith only [h₁,h₂,g.buffer,pole_dist z (7*g.T/8),sq_nonneg z.im,sq_nonneg g.d]

theorem guard_height : 2*g.δ ≤ g.Y := by
  have h₁ : g.X^2 ≤ 2*g.T*g.Y := by
    rw [g.span,g.rise,mul_pow]
    nlinarith only [congrArg (fun x => g.T^2*x) (Real.sin_sq_add_cos_sq g.α),
      mul_nonneg (sq_nonneg g.T) (sq_nonneg (1-Real.cos g.α))]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 48*g.d by linarith only [g.radius]) g.narrow 2
  apply le_of_mul_le_mul_left _ g.total
  linarith only [h₁,h₂,g.buffer,sq_nonneg g.d]

theorem edge : g.Edge g.active g.plate (g.flip g.plate) where
  inside := union_subset g.active_box (fun _ hz => hz.1)
  tangent := g.tangent
  active _ hz := hz.1.1.1.le
  middle _ := g.middle
  outside _ hx hx' hy hy' := Or.inr (g.outer hx hx' ((neg_neg_of_pos g.high).trans_le hy) hy'
    (le_of_not_gt fun hh => hy.not_gt (pole_below hh).2.2))
  guard _ hx hx' hy hy' := Or.inr (g.outer hx (by linarith only [hx',g.radius])
    (by linarith only [hy,g.guard_height]) hy' (g.guard_dist hx' hy))

theorem junction : g.Junction g.active g.plate (g.flip g.plate) := by
  refine ⟨g.active_plate,?_,g.plate_disjoint,g.edge,?_⟩
  · exact disjoint_left.mpr fun _ hz hw => disjoint_left.mp g.active_plate
      ((Set.ext_iff.mp g.flip_active _).mpr hz) hw
  rw [flip_active, Layout.flip_flip]
  exact g.edge

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
