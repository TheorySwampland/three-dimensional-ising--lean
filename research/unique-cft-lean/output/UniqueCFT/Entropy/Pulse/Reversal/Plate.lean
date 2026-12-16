module

public import UniqueCFT.Entropy.Pulse.Reversal.Crossing
public import UniqueCFT.Entropy.Pulse.Guarded
import Mathlib.Tactic.Linarith

/-! The edge neighborhood in rail coordinates includes the entire
downward vertical plate. Its portion in the inward wedge lies inside
the two open arms. The opposite wedge needs no restriction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

variable {p : Point}

namespace Speed

variable (s : Speed R h τ k)

def plate (w : Path) : Set Point :=
  railFrame R ⁻¹' upperWindow R h τ k w ∪ {p | p.2.2 < s.upperProfile w p.2.1}

theorem open_plate (w : Path) : IsOpen (s.plate w) :=
  ((open_upperWindow _ _ _ _ _).preimage (continuous_railFrame R)).union
    (isOpen_lt (continuous_snd.comp continuous_snd)
      ((s.continuous_upperProfile w).comp (continuous_fst.comp continuous_snd)))

theorem top_mem (hw : Path.Straight w) {x : ℝ} (hx : x ∈ Ioo 0 (duration h w)) :
    (s.top w).symm x ∈ Ioo 0 (duration h w) := by
  obtain ⟨hb₁,_⟩ := s.ends hw (a := 0) (fun h => (lt_irrefl _) h.1)
  obtain ⟨hb₂,_⟩ := s.ends hw (a := duration h w) (fun h => (lt_irrefl _) h.2)
  constructor
  · apply (s.top w).lt_iff_lt.mp
    rw [OrderIso.apply_symm_apply, top_apply, hb₁, mul_zero, add_zero]
    exact hx.1
  apply (s.top w).lt_iff_lt.mp
  rw [OrderIso.apply_symm_apply, top_apply, hb₂, mul_zero, add_zero]
  exact hx.2

theorem plate_covers (hw : Path.Straight w) {x : ℝ} (hx : x ∈ Ioo 0 (duration h w))
    (hu : u ≤ (s.rails hw).g x) : (0,x,u) ∈ s.plate w := by
  change u ≤ s.upperProfile w x at hu
  rcases hu.eq_or_lt with he | ht
  · subst u
    left
    rw [mem_preimage]
    have hc := s.edge_upper w ((s.top w).symm x)
    rw [OrderIso.apply_symm_apply] at hc
    rw [← hc,railFrame_twice]
    exact s.tip_window (s.top_mem hw hx)
  exact Or.inr ht

theorem plate_inward (hw : Path.Straight w) :
    region (s.rails hw).g ∩ s.plate w ⊆ railFrame R '' crossing R h τ k w := by
  intro p hp
  have hi : p ∈ region (s.upperProfile w) := hp.1
  have hv : s.upperProfile w p.2.1 < p.2.2 := by simpa [cover] using lt_cover hi p.2.1
  have hx : railFrame R p ∈ upperWindow R h τ k w :=
    hp.2.resolve_right (fun h => hv.not_gt h)
  have hq : (railFrame R p).2.2 < R := sub_lt_self _ (pos_of_mem hi)
  refine ⟨railFrame R p,s.crossing_of_window hx hq ?_,railFrame_twice _ _⟩
  intro a
  apply (spacelike_railFrame R _ _).mp
  rw [railFrame_twice,sweepPoint,s.edge_upper]
  have ht : s.upperProfile w (s.top w a) <
      p.2.2 + (p.2.1-s.top w a)^2 / p.1 := lt_cover hi _
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (pos_of_mem hi)] at ht
  simp only [spacelike]
  linarith only [ht]

/-- The repair interval can be chosen after the requested point.
Its endpoints always stay strictly between the two caps. -/
theorem compact_repair (hw : Path.Straight w) {x : ℝ} (hx : x ∈ Ioo 0 (duration h w)) :
    ∃ b c : ℝ, 0 < b ∧ c < duration h w ∧ x ∈ Icc b c ∧
      ∀ y ∉ Icc b c, (s.rails hw).g y = 0 := by
  refine ⟨min x (τ*h),max x (duration h w-τ*h),lt_min hx.1 (mul_pos s.shoulder s.step),
    max_lt hx.2 (sub_lt_self _ (mul_pos s.shoulder s.step)),⟨min_le_left ..,le_max_left ..⟩,?_⟩
  intro y hy
  rcases le_or_gt (min x (τ*h)) y with hl | hl
  · have hr : max x (duration h w-τ*h) < y := lt_of_not_ge (fun h => hy ⟨hl,h⟩)
    exact (s.profiles_after hw ((le_max_right _ _).trans hr.le)).1
  exact (s.profiles_before w (hl.le.trans (min_le_right _ _))).1

end Speed

end UniqueCFT.Entropy.Pulse
end
