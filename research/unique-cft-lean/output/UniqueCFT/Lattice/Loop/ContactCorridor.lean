module

public import UniqueCFT.Lattice.Loop.ContactRefinedRegion
import Mathlib.Tactic.Linarith

/-!
The opening is one or two narrow corridors. In the coordinates of
a radial ray, the upper edge avoids the tangent disk and the lower
edge stays in the auxiliary disk until the depth cutoff. Strict and
weak versions will give the same closure.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Real Metric Curve

variable (p : Board) {o : Bool} {z w : ℂ}

def channel (o : Bool) : Set ℂ :=
  {z | |side p.m z| < 2*p.ρ ∧ height p.m o z < p.D-3*p.ρ/2 ∧
    p.ρ^2 < side p.m z^2 + (p.D-p.ρ-height p.m o z)^2 ∧
    (p.L+4*p.ρ < height p.m o z ∨
      side p.m z^2 + (p.L+12*p.ρ-height p.m o z)^2 < (10*p.ρ)^2)}

def rimmed (o : Bool) : Set ℂ :=
  {z | |side p.m z| ≤ 2*p.ρ ∧ height p.m o z ≤ p.D-3*p.ρ/2 ∧
    p.ρ^2 ≤ side p.m z^2 + (p.D-p.ρ-height p.m o z)^2 ∧
    (p.L+4*p.ρ ≤ height p.m o z ∨
      side p.m z^2 + (p.L+12*p.ρ-height p.m o z)^2 ≤ (10*p.ρ)^2)}

theorem channel_open (o : Bool) : IsOpen (p.channel o) := by
  have hx := (Reverse.lines_side p.m).cont
  have hy := (Reverse.lines_height p.m o).cont
  exact (isOpen_lt hx.abs continuous_const).inter
    ((isOpen_lt hy continuous_const).inter
      ((isOpen_lt continuous_const ((hx.pow 2).add ((continuous_const.sub hy).pow 2))).inter
        ((isOpen_lt continuous_const hy).union
          (isOpen_lt ((hx.pow 2).add ((continuous_const.sub hy).pow 2)) continuous_const))))

theorem rimmed_closed (o : Bool) : IsClosed (p.rimmed o) := by
  have hx := (Reverse.lines_side p.m).cont
  have hy := (Reverse.lines_height p.m o).cont
  exact (isClosed_le hx.abs continuous_const).inter
    ((isClosed_le hy continuous_const).inter
      ((isClosed_le continuous_const ((hx.pow 2).add ((continuous_const.sub hy).pow 2))).inter
        ((isClosed_le continuous_const hy).union
          (isClosed_le ((hx.pow 2).add ((continuous_const.sub hy).pow 2)) continuous_const))))

theorem channel_closure (o : Bool) : closure (p.channel o) ⊆ p.rimmed o := by
  apply closure_minimal _ (p.rimmed_closed o)
  rintro z ⟨hx,hy,hz,hb⟩
  exact ⟨hx.le,hy.le,hz.le,hb.imp le_of_lt le_of_lt⟩

theorem rimmed_height (hz : z ∈ p.rimmed o) : p.L+2*p.ρ ≤ height p.m o z := by
  rcases hz.2.2.2 with h|h
  · linarith only [h,p.pos]
  by_contra! he
  have hs : 10*p.ρ < p.L+12*p.ρ-height p.m o z := by linarith only [he]
  linarith only [h,sq_nonneg (side p.m z),
    (sq_lt_sq₀ (by linarith only [p.pos]) (by linarith only [hs,p.pos])).mpr hs]

theorem channel_height (hz : z ∈ p.channel o) : 0 < height p.m o z := by
  have he := p.rimmed_height (p.channel_closure o (subset_closure hz))
  linarith only [he,p.lower,p.pos]

theorem channel_mem (ho : p.active o) (hz : z ∈ p.channel o) : z ∈ p.E := by
  have hy := p.channel_height hz
  apply p.ray_mem ho hz.1 hy
  constructor
  · have hh := p.rimmed_height (p.channel_closure o (subset_closure hz))
    exact lt_of_lt_of_le (by linarith only [hh,p.pos] : p.L < height p.m o z)
      ((le_abs_self _).trans (height_le_norm _ _ _))
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith only [p.lower,p.step] : 0 ≤ p.D)).mp
  rw [← height_sq p.m o]
  have hx := pow_le_pow_left₀ (abs_nonneg _) hz.1.le 2
  rw [sq_abs] at hx
  linarith only [hx,pow_le_pow_left₀ hy.le hz.2.1.le 2,
    mul_le_mul_of_nonneg_right p.small_outer p.pos.le,sq_pos_of_pos p.pos]

theorem channel_hole (ho : p.active o) : p.channel o ⊆ p.hole := by
  intro z hz
  refine ⟨p.channel_mem ho hz,hz.1,?_⟩
  rintro ⟨b,_,hb⟩
  have hp : 0 < height p.m b z := by
    rcases hb with h|h|h
    · linarith only [h,p.small_outer,p.pos]
    · linarith only [(abs_lt.mp (outerBase_bound h).2).1,p.small_outer,p.pos]
    linarith only [(abs_lt.mp h.1).1,p.small_inner,p.pos]
  have he : b = o := by
    by_contra hn
    have hh : b = !o := by cases b <;> cases o <;> simp_all
    rw [hh,height,orient_not] at hp
    exact (neg_pos.mp hp).not_ge (p.channel_height hz).le
  subst b
  rcases hb with hb|hb|hb
  · exact hz.2.1.not_ge hb.le
  · have hn := (mem_outerBase p.pos).mp hb
    rw [sub_sq_comm] at hn
    exact hn.not_ge hz.2.2.1.le
  rcases hz.2.2.2 with ht|ht
  · linarith only [ht,(abs_lt.mp hb.1).2]
  have hn := hb.2
  rw [sub_sq_comm] at hn
  exact hn.not_ge ht.le

theorem rimmed_of_hole (hz : z ∈ p.hole) : ∃ o, p.active o ∧ z ∈ p.rimmed o := by
  obtain ⟨he,hx,ht⟩ := hz
  obtain ⟨o,ho,hy⟩ := p.ray_choice he hx
  have hl : p.L < ‖z‖ := (p.track.band z he).1
  have hh := near_arc p.pos p.small_inner hy hx.le (by
    rw [height_sq]
    exact pow_le_pow_left₀ (by linarith only [p.lower]) hl.le 2)
  refine ⟨o,ho,hx.le,le_of_not_gt (fun hi => ht ⟨o,ho,Or.inl hi⟩),?_,?_⟩
  · apply le_of_not_gt
    intro hi
    rw [sub_sq_comm] at hi
    exact ht ⟨o,ho,Or.inr (Or.inl ((mem_outerBase p.pos).mpr hi))⟩
  by_cases ha : p.L+4*p.ρ ≤ height p.m o z
  · exact Or.inl ha
  right
  apply le_of_not_gt
  intro hn
  rw [sub_sq_comm] at hn
  have hv : |height p.m o z-p.L| < 4*p.ρ :=
    abs_lt.mpr ⟨by linarith only [hh,p.pos],by linarith only [not_le.mp ha]⟩
  exact ht ⟨o,ho,Or.inr (Or.inr ⟨hv,hn⟩)⟩

theorem hole_closure : closure p.hole ⊆ p.E := by
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_closure_iff.mp hz _ p.positive
  exact p.hole_inside hw ((dist_comm w z).trans_lt hd)

theorem channel_gap : Disjoint (closure (p.channel false)) (closure (p.channel true)) := by
  apply disjoint_left.mpr
  intro z hz hw
  have h₁ : p.L+2*p.ρ ≤ projection z p.m :=
    p.rimmed_height (p.channel_closure false hz)
  have h₂ : p.L+2*p.ρ ≤ -projection z p.m :=
    p.rimmed_height (p.channel_closure true hw)
  linarith only [h₁,h₂,p.lower,p.pos]

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
