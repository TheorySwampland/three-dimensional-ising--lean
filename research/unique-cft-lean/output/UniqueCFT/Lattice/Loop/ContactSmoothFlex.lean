module

public import UniqueCFT.Lattice.Loop.ContactSmoothGate
public import UniqueCFT.Lattice.Curve.Flex
public import UniqueCFT.Lattice.Curve.GuardCover
import Mathlib.Tactic.Linarith

/-! The second line cut tolerates a whole interval of transverse
levels. The two disk groups and the outer channel remain fixed
while changing the interior and exterior edges of the read strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size

open Set Metric Curve LineCut Narrow

variable {m L ρ r a b : ℝ} {o i : Bool} {z w : ℂ} (s : Size L ρ r)

theorem smooth_side (hz : z ∈ (s.smoothLine m o).support)
    (hj : z ∉ (s.smoothLine m o).joint) (hx : |side m z| ≤ 7*r/4) :
    ∃ j, innerSide m L ρ r o j z := by
  have hu : |side m z| < ρ/2 := by linarith only [s.thin,s.rad,hx]
  have hv := s.smooth_support hz
  have hc : z ∈ core m L ρ r o := hv.resolve_right fun he =>
    hj (by change z ∈ (s.line m o).joint; rw [s.joint_eq]; exact he)
  have hh : z ∉ innerBase m L ρ o := by
    intro he
    rcases hz with (hz|hz)|hz
    · exact hu.not_ge (side_piece hz.1).1.le
    · exact hu.not_ge (side_piece hz.1).1.le
    exact hz.1 (subset_closure (Or.inl (Or.inr he)))
  have ht := hc.2
  rw [depth_small (by linarith only [hx,s.rad] : |side m z| ≤ 2*r)] at ht
  have hy : |height m o z-L| < 4*ρ := by
    rw [offset] at ht
    exact abs_lt.mpr (by constructor <;> linarith only [(abs_lt.mp ht).1,
      (abs_lt.mp ht).2,s.thin,s.rad])
  have hl (j : Bool) : radius L ρ j - r - δ r < high m L ρ o j z := by
    rw [offset_eq m L ρ o j] at ht
    linarith only [(abs_lt.mp ht).1,s.positive]
  by_cases h₀ : L^2 < side m z ^ 2 + height m o z ^ 2
  · refine ⟨true,?_,hl true⟩
    change side m z ^ 2 + (L+12*ρ-height m o z)^2 ≤ (10*ρ)^2
    rw [sub_sq_comm]
    exact le_of_not_gt fun h => hh ⟨hu,hy,h₀,h⟩
  exact ⟨false,le_of_not_gt h₀,hl false⟩

theorem smooth_kept (d : (s.smoothLine m o).Bend a b) (i : Bool) :
    ((s.smoothLine m o).flex d).keep i ⊆ (s.smoothLine m o).ends i ∪ rim m L ρ r o := by
  rw [flex_keep]
  intro z hz
  have hp : 0 < orient i (side m z) := hz.1.2.2
  have hx : orient i (side m z) ≤ 7*r/4 := hz.2.trans d.high
  obtain ⟨j,hj⟩ := s.smooth_side hz.1.1 hz.1.2.1 (by rwa [coord_abs hp])
  rcases lt_or_ge r ‖localFrame m L ρ r o j z‖ with ht|ht
  · left
    change z ∈ (s.line m o).ends i
    refine s.mem_ends.mpr ⟨j,hp,by linarith only [hx,s.rad],?_,ht⟩
    have hh := s.side_lt hj (by rwa [coord_abs hp])
    exact abs_lt.mpr (by constructor <;> linarith only [hj.2,hh,s.tiny,s.rad])
  refine Or.inr ((joint_or_rim ht).resolve_left ?_)
  rw [← s.joint_eq]
  exact hz.1.2.1

theorem smooth_buffer (d : (s.smoothLine m o).Bend a b) (i : Bool) :
    thickening (2*δ r) (((s.smoothLine m o).flex d).cut i) ⊆ (s.smoothLine m o).ends i := by
  rw [flex_cut]
  intro w hw
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hw
  have hp : 5*r/4 ≤ orient i (side m z) := d.low.trans hz.2.1
  have hx : orient i (side m z) ≤ 7*r/4 := hz.2.2.trans d.high
  have h₀ : 0 < orient i (side m z) := by linarith only [hp,s.rad]
  obtain ⟨j,hj⟩ := s.smooth_side hz.1.1 hz.1.2.1 (by rwa [coord_abs h₀])
  have ha : r ≤ |side m z| := by rw [coord_abs h₀]; linarith only [hp,s.rad]
  have hu : high m L ρ o j z + 2*δ r < radius L ρ j :=
    away_apex_two s.rad (s.lower' j) (s.upper j) ha hj.1
  have h₁ : |orient i (side m w)-orient i (side m z)| < 2*δ r := by
    rw [orient_dist]
    exact (side_dist m w z).trans_lt hd
  have h₂ := abs_lt.mp ((high_dist m L ρ o j w z).trans_lt hd)
  have h₃ : r < orient i (side m w) := by linarith only [(abs_lt.mp h₁).1,hp,s.tiny,s.rad]
  change w ∈ (s.line m o).ends i
  refine s.mem_ends.mpr ⟨j,s.rad.trans h₃,?_,?_,?_⟩
  · linarith only [(abs_lt.mp h₁).2,hx,s.tiny,s.rad]
  · exact abs_lt.mpr (by constructor <;> linarith only [h₂.1,h₂.2,hj.2,hu,s.rad,s.tiny])
  exact h₃.trans_le ((le_abs_self _).trans (by rw [abs_orient]; exact norm_side _ _ _ _ _ _ _))

theorem smooth_flex (d : (s.smoothLine m o).Bend a b) :
    ((s.smoothLine m o).flex d).Valid :=
  (s.smooth_valid m o).flex d (s.smooth_kept d) fun i => (s.smooth_buffer d i).trans subset_union_left

theorem smooth_flex_regions (d : (s.smoothLine m o).Bend a b) :
    ((s.smoothLine m o).flex d).gate.Regions := by
  have hb : CurveCover (frontier (closure (tightWhole m L ρ o))ᶜ) := by
    rw [frontier_compl]
    exact (tightWhole_cover s.range s.pos s.small o).mono frontier_closure_subset
  have hh : CurveCover (frontier (room m L ρ r o)ᶜ) := by
    rw [frontier_compl]
    exact s.room_cover m o
  exact (s.smooth_flex d).regions (tightPiece_cover s.range s.pos s.small o false)
    (tightPiece_cover s.range s.pos s.small o true) (Reverse.cover_diff hb hh) hh
    (d.level (lineSegment_cover m)) (fun k _ => s.base_record m o (tag k))
    (fun i k _ => s.piece_record m o (tag k) i)

theorem smooth_flex_regular {allowed : ℝ → Prop}
    {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop} {C : Bool → Set ℂ}
    (ha : allowed r) (d : (s.smoothLine m o).Bend a b)
    (hc : ((s.smoothLine m o).flex d).Protect C)
    (had : admit (((s.smoothLine m o).flex d).gateWith C) (closure (tightWhole m L ρ o))ᶜ
      (tightPiece m L ρ o false) (tightPiece m L ρ o true)) :
    RegularBridge allowed admit (innerBase m L ρ o)
      (tightPiece m L ρ o false) (tightPiece m L ρ o true) := by
  refine .turn ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_gap _ _ _ _).mono (tight_sub _ _ _ _ _) (tight_sub _ _ _ _ _))
    (tightWhole_cover s.range s.pos s.small o) ?_
  have h := s.smooth_flex d
  exact .split _ (h.cutsWith hc) (h.opensWith C) (rim_cover m L ρ r o)
    (h.regionsWith hc (s.smooth_flex_regions d)) had fun k _ => regular (b := tag k) s.rad ha

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size
end
