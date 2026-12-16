module

public import UniqueCFT.Entropy.Repair.Join.WindowTrap
public import UniqueCFT.Entropy.Repair.Join.Tracked
public import UniqueCFT.Entropy.Repair.Join.Right
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two orientations of each actual section admit the same
window enlargement at every offset up to its midpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Geometry.RepairField Sweep Sweep.Anchor Set Metric Real

variable {j : Half}

theorem matched (hs : j.Sized) (ht : j.Track) (hright : j.Right) : j.Matched := by
  intro N R r a β x g hn hR hr hrR hRr ho hb hx he hg hi
  have hp := patch_chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny
  have h₁ := mul_le_mul_of_nonneg_left hrR hn.le
  have h₂ := mul_le_mul_of_nonneg_left hRr hn.le
  have h₃ : N*|j.signed R r| ∈ Icc (g.T/3) (2*g.T/3) := by
    rw [he]
    unfold signed
    cases j.convex <;> simp only [Bool.false_eq_true,↓reduceIte,abs_neg,abs_of_pos hR,abs_of_pos hr]
    all_goals constructor <;> linarith only [h₁,h₂]
  have h₄ : g.T ≤ (chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny).T := by
    linarith only [he,hp.radius,hp.inner]
  have h₅ : N*j.other R r = g.T - N*|j.signed R r| := by
    rw [he,← j.total hR hr,mul_add,add_sub_cancel_left]
  have h₆ : 0 < N*j.other R r := mul_pos hn (j.positive hR hr).2
  have hl := hs a ho.toTiny
  have hL : j.length a ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by linarith only [hl.1,ho.pos],by linarith only [hl.2,ho.small]⟩
  have hx' : x ∈ Icc 0 (j.length a) :=
    ⟨hx.1,hx.2.trans (half_le_self hL.1.le)⟩
  have hh := ht.branch hp hn hR hr ho hx' (by linarith only [hx.2,hb,hl.1] : x+β ≤ j.length a)
  rw [← hp.body_eq,← j.turn hR hr,← j.point hR hr,h₅]
  refine window_trap hg hi (measurable_side ?_ _ _ _ _ _) ?_ ?_ ?_
  · exact (chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny).measurable_body
  · intro z hz hv hu ha
    have hl' : (g.localAt (N*|j.signed R r|) z).re < 0 := by
      rw [g.local_pivot]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hu) g.sine
    have hn' := window_norm hg hi hz
    have hy := (abs_lt.mp (g.local_touch hz hi)).1
    have hm := (hh.mem hg.range hl'.le (hg.left_limit hi hz).le hy
      (by linarith only [hn',h₄,g.total]) (.inr (by rw [g.local_dist]; exact hv.2.1))).mp ha
    rwa [g.front_left hu.le,← g.local_dist]
  · intro z hz hq hd
    rw [j.point hR hr,j.turn hR hr]
    rw [← h₅] at hd
    exact offset_avoid (ht.initial hp hn hR hr ho) hL g.total h₄ h₃ h₆
      (hright hp hn hR hr ho) hx hz hq hd
  intro z hz
  exact ht.avoid hp hn hR hr ho hx' (by linarith only [g.total])
    (by linarith only [h₁,he,hp.outer]) (by linarith only [h₂,he,hp.inner])
    (by linarith only [h₄,g.total]) hz

theorem arc₀_matched : arc₀.Matched := matched arc₀_size arc₀_track arc₀_right
theorem back₀_matched : back₀.Matched := matched back₀_size back₀_track back₀_right
theorem arc₁_matched : arc₁.Matched := matched arc₁_size arc₁_track arc₁_right
theorem back₁_matched : back₁.Matched := matched back₁_size back₁_track back₁_right
theorem arc₂_matched : arc₂.Matched := matched arc₂_size arc₂_track arc₂_right
theorem back₂_matched : back₂.Matched := matched back₂_size back₂_track back₂_right
theorem arc₃_matched : arc₃.Matched := matched arc₃_size arc₃_track arc₃_right
theorem back₃_matched : back₃.Matched := matched back₃_size back₃_track back₃_right
end UniqueCFT.Entropy.Repair.Join.Half
end
