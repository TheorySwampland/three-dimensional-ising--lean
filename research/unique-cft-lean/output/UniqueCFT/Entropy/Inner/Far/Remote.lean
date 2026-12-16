module

public import UniqueCFT.Entropy.Inner.Far.RemoteAcross
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! The bounded side is placed first in each separation estimate.
Choosing its nearest one of the four tips makes the choice independent
of the point on the other side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid

open Set

variable {g : Column} (h : g.Valid) {r : ℝ} {P Q : Set ℂ}
include h

theorem fee_nearest (hr : r ∈ Icc g.N (2*g.N)) (hp : P ⊆ g.box r)
    (hh : ∀ z ∈ P, ∀ w ∈ Q, ∃ i j, g.ρ ≤ 8*dist z w ∧ ‖z-g.tip r i j‖ ≤ 26*dist z w) :
    g.fee r P Q := by
  intro z hz
  have ht := g.tip_mem r true true
  obtain ⟨t,he,hl⟩ := Finset.exists_min_image (g.tips r) (fun p => ‖z-p‖) ⟨_,ht⟩
  refine ⟨t,he,(hl _ ht).trans ((norm_sub_le _ _).trans ?_),?_⟩
  · linarith only [h.box_norm (h.scale.le.trans hr.1) (hp hz),h.tip_bound hr true true,h.length_pos]
  intro w hw
  obtain ⟨i,j,hd,hu⟩ := hh z hz w hw
  exact max_le (by linarith only [h.depth_pos,hd]) ((hl _ (g.tip_mem r i j)).trans
    (by linarith only [hd,hu,h.depth_pos]))

theorem far_inside (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) :
    g.fee r (g.wing r true \ g.keep r true)
      ((g.keep r true \ (g.band r true true ∪ g.band r true false)) ∪
        g.wing r false ∪ g.J r) := by
  refine h.fee_nearest hr (fun _ hz => h.upper_box hr hz.1) ?_
  intro z hz w hw
  have hh : g.adjacent r w ∨ w ∈ g.wing r false := by
    rcases hw with (hw|hw)|hw
    · exact Or.inl (h.retained_adjacent hw)
    · exact Or.inr hw
    · exact Or.inl (h.joint_adjacent hw)
  rcases hh with ha|ha
  · obtain ⟨i,j,hd,hu,_⟩ := h.far_adjacent hr hφ hz ha
    exact ⟨i,j,hd,hu⟩
  · exact h.across_inside hr hφ hz ha

theorem far_outside (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) :
    g.fee r ((g.keep r false \ (g.band r false true ∪ g.band r false false)) ∪
        g.wing r true ∪ g.J r) (g.wing r false \ g.keep r false) := by
  have hh {z : ℂ} (hz : z ∈ (g.keep r false \ (g.band r false true ∪ g.band r false false)) ∪
      g.wing r true ∪ g.J r) : g.adjacent r z ∨ z ∈ g.wing r true := by
    rcases hz with (hz|hz)|hz
    · exact Or.inl (h.retained_adjacent hz)
    · exact Or.inr hz
    · exact Or.inl (h.joint_adjacent hz)
  refine h.fee_nearest hr (fun _ hz => (hh hz).elim (h.adjacent_box hr) (h.upper_box hr)) ?_
  intro z hz w hw
  rcases hh hz with ha|ha
  · obtain ⟨i,j,hd,_,hu⟩ := h.far_adjacent hr hφ hw ha
    rw [dist_comm w z] at hd hu
    exact ⟨i,j,hd,hu⟩
  · exact h.across_outside hr hφ ha hw

end UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid
end
