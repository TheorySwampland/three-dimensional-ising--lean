module

public import UniqueCFT.Lattice.Loop.ContactSmoothBoundary
public import UniqueCFT.Lattice.Loop.ContactReverse
import Mathlib.Tactic.Linarith

/-! Use the flared collar in the second line cut. Only the
geometry at distances below three halves of the small disk radius
enters the two transverse estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Reverse Narrow

variable {m L ρ r : ℝ} {o i : Bool} {z : ℂ}

namespace Reverse.Size
variable (s : Size L ρ r)

def smoothLine (m : ℝ) (o : Bool) : LineCut :=
  {s.line m o with
    U := tightPiece m L ρ o false
    V := tightPiece m L ρ o true
    B := (closure (tightWhole m L ρ o))ᶜ
    hole := (room m L ρ r o)ᶜ}

def smoothGate (m : ℝ) (o : Bool) : Gate := (s.smoothLine m o).gate

theorem smooth_support (hz : z ∈ (s.smoothLine m o).support) :
    z ∈ room m L ρ r o := by
  rcases hz with (hz|hz)|hz
  · exact s.inside_room m o (subset_closure (Or.inl (Or.inl hz)))
  · exact s.inside_room m o (subset_closure (Or.inr hz))
  exact by_contra hz.2

theorem smooth_narrow (hz : z ∈ (s.smoothLine m o).support)
    (hx : |side m z| ≤ 3*r/2) : z ∈ outside m L ρ o \ hole m L ρ r o := by
  have hu : |side m z| < ρ/2 := by linarith only [s.thin,s.rad,hx]
  have hv (i) : z ∉ closure (innerPiece m L ρ o i) := by
    intro he
    exact hu.not_ge (closure_minimal (fun _ h => (side_piece h).1.le)
      (isClosed_le (continuous_const (y := ρ/2)) (side_continuous m).abs) he)
  refine ⟨?_,?_⟩
  · intro he
    rw [whole,closure_union,closure_union] at he
    have hi := (he.resolve_right (hv true)).resolve_left (hv false)
    have hh : innerBase m L ρ o ⊆ tightWhole m L ρ o :=
      subset_union_right.trans subset_union_left
    rcases hz with (hz|hz)|hz
    · exact hv false (subset_closure hz.1)
    · exact hv true (subset_closure hz.1)
    exact hz.1 (closure_mono hh hi)
  intro hh
  exact hh.2 ((s.smooth_support hz).imp s.core_collar id)

theorem smooth_keep (hz : z ∈ (s.smoothLine m o).keep i) :
    z ∈ outside m L ρ o \ hole m L ρ r o :=
  s.smooth_narrow hz.1.1 ((coord_abs hz.1.2.2).trans_le hz.2)

theorem smooth_deep (m : ℝ) (o : Bool) :
    (s.smoothGate m o).separated (s.smoothLine m o).hole
      ((s.smoothLine m o).U ∪ (s.smoothLine m o).B)ᶜ := by
  right
  intro z hz _
  have hc : z ∈ closure (tightWhole m L ρ o) := by_contra fun hn => hz (Or.inr hn)
  refine ⟨s.in_bound (s.room_box (s.inside_room m o hc)),fun w hw _ => ?_⟩
  by_contra! hd
  have he : w ∈ thickening (δ r) (closure (tightWhole m L ρ o)) :=
    mem_thickening_iff.mpr ⟨z,hc,(dist_comm w z).trans_lt hd⟩
  rw [thickening_closure] at he
  exact hw (Or.inl (s.core_thick m o he))

theorem smooth_valid (m : ℝ) (o : Bool) : (s.smoothLine m o).Valid where
  bound _ hz := s.bound (s.room_box (s.smooth_support hz))
  inlet _ hz := lt_trans (half_pos s.pos) hz.1.1
  outlet _ hz := neg_pos.mp (lt_trans (half_pos s.pos) hz.1.1)
  left := disjoint_left.mpr fun _ hz hh => hh (subset_closure (Or.inl (Or.inl hz)))
  right := disjoint_left.mpr fun _ hz hh => hh (subset_closure (Or.inr hz))
  hole := compl_subset_compl.mpr (s.inside_room m o)
  deep := s.smooth_deep m o
  middle := by
    intro z hz
    have hj : z ∈ joint m L ρ r o := by rw [← s.joint_eq]; exact hz
    exact ⟨fun hh => (s.joint_inside hj).1 (closure_mono (tightWhole_sub _ _ _ _) hh),
      fun he => he (Or.inr hj)⟩
  narrow := (s.valid m o).narrow
  axis := by
    intro z hz hx
    have he : side m z = 0 := hx
    have hn := s.smooth_narrow (m := m) (o := o) (z := z) (Or.inr hz)
      (by rw [he,abs_zero]; linarith only [s.rad])
    exact (s.valid m o).axis z hn hx
  retained := by
    intro i z hz
    exact (s.valid m o).retained i ⟨⟨Or.inr (s.smooth_keep hz),hz.1.2⟩,hz.2⟩
  buffer := by
    intro i w hw
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hw
    exact (s.valid m o).buffer i (mem_thickening_iff.mpr
      ⟨z,⟨⟨⟨Or.inr (s.smooth_keep hz.1),hz.1.1.2⟩,hz.1.2⟩,hz.2⟩,hd⟩)
  ends := (s.valid m o).ends
  groups := s.groups m o

theorem smooth_regions (m : ℝ) (o : Bool) : (s.smoothGate m o).Regions := by
  have hb : CurveCover (frontier (closure (tightWhole m L ρ o))ᶜ) := by
    rw [frontier_compl]
    exact (tightWhole_cover s.range s.pos s.small o).mono frontier_closure_subset
  have hh : CurveCover (frontier (room m L ρ r o)ᶜ) := by
    rw [frontier_compl]
    exact s.room_cover m o
  exact (s.smooth_valid m o).regions (tightPiece_cover s.range s.pos s.small o false)
    (tightPiece_cover s.range s.pos s.small o true) (cover_diff hb hh) hh
    (lineSegment_cover m) (fun k _ => s.base_record m o (tag k))
    (fun i k _ => s.piece_record m o (tag k) i)

end Reverse.Size

theorem smooth_regular {allowed : ℝ → Prop} {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    (s : Size L ρ r) (ha : allowed r) (o : Bool)
    (had : admit (s.smoothGate m o) (closure (tightWhole m L ρ o))ᶜ
      (tightPiece m L ρ o false) (tightPiece m L ρ o true)) :
    RegularBridge allowed admit (innerBase m L ρ o)
      (tightPiece m L ρ o false) (tightPiece m L ρ o true) := by
  refine .turn ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_gap _ _ _ _).mono (tight_sub _ _ _ _ _) (tight_sub _ _ _ _ _))
    (tightWhole_cover s.range s.pos s.small o) ?_
  have h := s.smooth_valid m o
  exact .split (s.smoothGate m o) h.cuts h.opens (rim_cover m L ρ r o)
    (s.smooth_regions m o) had fun k _ => regular (b := tag k) s.rad ha

end UniqueCFT.Entropy.Sweep.ArcLoop
end
