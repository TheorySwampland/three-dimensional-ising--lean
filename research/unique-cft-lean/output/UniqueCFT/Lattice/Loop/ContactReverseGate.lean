module

public import UniqueCFT.Lattice.Loop.ContactReverseBoundary
public import UniqueCFT.Lattice.Loop.ContactReverseEnd
public import UniqueCFT.Lattice.Loop.ContactRegion
import Mathlib.Tactic.Linarith

/-! The second cut is carried out in the open exterior. Its local
records are the two opposing disk contacts. They are separated by
the full gap between the large circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve

variable {m L ρ r : ℝ} {o i b : Bool} {z w : ℂ}

def tag (k : ℕ) := decide (k ≠ 0)

theorem collect_pair (f : Bool → Set ℂ) :
    collect (fun k => f (tag k)) 2 = f false ∪ f true := by
  ext z
  simp only [collect,mem_iUnion,mem_union]
  constructor
  · rintro ⟨k,hk,hz⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact Or.inl hz
    exact Or.inr hz
  rintro (hz|hz)
  · exact ⟨0,by decide,hz⟩
  exact ⟨1,by decide,hz⟩

theorem collect_first (f : ℕ → Set ℂ) : collect f 1 = f 0 := by
  ext z
  simp [collect]

theorem collect_none (f : ℕ → Set ℂ) : collect f 0 = ∅ := by simp [collect]

def group (m L ρ r : ℝ) (o b : Bool) :=
  piece m L ρ r o b false ∪ base m L ρ r o b ∪ piece m L ρ r o b true

theorem group_height (hz : z ∈ group m L ρ r o b) : high m L ρ o b z < radius L ρ b := by
  have hh : |high m L ρ o b z-(radius L ρ b-r)| < r := by
    rcases hz with (hz|hz)|hz
    · exact hz.2.2.1
    · exact (base_bound hz).2
    exact hz.2.2.1
  linarith only [(abs_lt.mp hh).2]

namespace Size

variable (s : Size L ρ r)

def line (m : ℝ) (o : Bool) : LineCut where
  B := outside m L ρ o
  U := innerPiece m L ρ o false
  V := innerPiece m L ρ o true
  hole := hole m L ρ r o
  x := side m
  count := 2
  base k := base m L ρ r o (tag k)
  piece i k := piece m L ρ r o (tag k) i
  seam := rim m L ρ r o
  ρ := r
  δ := δ r
  R := 20
  positive := s.positive
  radius := by norm_num
  small := s.tiny
  lip := side_dist m

theorem joint_eq (m : ℝ) (o : Bool) : (s.line m o).joint = joint m L ρ r o :=
  collect_pair (base m L ρ r o)

theorem ends_eq (m : ℝ) (o i : Bool) :
    (s.line m o).ends i = piece m L ρ r o false i ∪ piece m L ρ r o true i :=
  collect_pair (fun b => piece m L ρ r o b i)

theorem mem_ends : z ∈ (s.line m o).ends i ↔ ∃ b, z ∈ piece m L ρ r o b i := by
  rw [s.ends_eq]
  exact ⟨fun h => h.elim (fun hh => ⟨false,hh⟩) (fun hh => ⟨true,hh⟩),
    fun ⟨b,hb⟩ => by cases b; exact Or.inl hb; exact Or.inr hb⟩

theorem keep_in (hz : z ∈ (s.line m o).keep i) :
    z ∈ outside m L ρ o \ hole m L ρ r o := by
  have hp : 0 < orient i (side m z) := hz.1.2.2
  have h : |side m z| ≤ 3*r/2 := by rw [coord_abs hp]; exact hz.2
  have hs : |side m z| ≤ ρ/2 := by linarith only [h,s.thin,s.rad]
  have he : z ∈ (innerPiece m L ρ o false ∪ innerPiece m L ρ o true) ∪
      (outside m L ρ o \ hole m L ρ r o) := hz.1.1
  rcases he with (he|he)|he
  · exact ((side_piece he).1.not_ge hs).elim
  · exact ((side_piece he).1.not_ge hs).elim
  exact he

theorem support_in (hz : z ∈ (s.line m o).support) : z ∈ box m L ρ o := by
  change z ∈ (innerPiece m L ρ o false ∪ innerPiece m L ρ o true) ∪
    (outside m L ρ o \ hole m L ρ r o) at hz
  rcases hz with (hz|hz)|hz
  · exact s.whole_in (piece_whole hz)
  · exact s.whole_in (piece_whole hz)
  have hu : z ∈ collar m L ρ r o ∪ joint m L ρ r o :=
    by_contra fun hn => hz.2 ⟨hz.1,hn⟩
  rcases hu with hu|hu|hu
  · exact hu.1
  · exact s.base_box hu
  exact s.base_box hu

theorem gap (i : Bool) :
    Disjoint (innerPiece m L ρ o i) (s.line m o).B := by
  apply disjoint_left.mpr
  intro z hz hw
  exact hw (subset_closure (piece_whole hz))

theorem across (m : ℝ) (o : Bool) : (s.line m o).gate.separated (s.line m o).hole
    ((s.line m o).U ∪ (s.line m o).B)ᶜ := by
  right
  intro z hz _
  have he : z ∈ closure (whole m L ρ o) := by_contra fun hn => hz (Or.inr hn)
  have ht : z ∈ thickening (δ r) (closure (whole m L ρ o)) :=
    mem_thickening_iff.mpr ⟨z,he,(dist_self z).trans_lt s.positive⟩
  rw [thickening_closure] at ht
  exact ⟨s.in_bound (s.thick m o ht).1,fun _ hw _ => s.deep he hw⟩

include s in
theorem group_bound (hz : z ∈ group m L ρ r o b) : ‖z‖ ≤ 20 := by
  rcases hz with (hz|hz)|hz
  · exact s.piece_bound hz
  · exact s.in_bound (s.base_box hz)
  exact s.piece_bound hz

include s in
theorem group_apart (hz : z ∈ group m L ρ r o true) (hw : w ∈ group m L ρ r o false) :
    δ r ≤ dist z w := by
  have hp : L+12*ρ-height m o z < 10*ρ := group_height hz
  have hq : height m o w < L := group_height hw
  linarith only [hp,hq,s.tiny,s.rad,s.thin,(le_abs_self _).trans (height_dist m o z w)]

theorem groups (m : ℝ) (o : Bool) (k : ℕ) (hk : k < (s.line m o).count) :
    (s.line m o).gate.separated ((s.line m o).gate.group k) ((s.line m o).gate.before k) := by
  change k < 2 at hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · right
    intro z hz _
    simp only [Gate.before,collect_none,union_empty,mem_empty_iff_false] at hz
  left
  intro z hz _
  change z ∈ group m L ρ r o true at hz
  refine ⟨s.group_bound hz,fun w hw _ => ?_⟩
  rw [Gate.before,collect_first,collect_first,collect_first] at hw
  exact s.group_apart hz hw

theorem valid (m : ℝ) (o : Bool) : (s.line m o).Valid where
  bound _ hz := s.bound (s.support_in hz)
  inlet _ hz := lt_trans (half_pos s.pos) hz.1
  outlet _ hz := neg_pos.mp (lt_trans (half_pos s.pos) hz.1)
  left := s.gap false
  right := s.gap true
  hole := sdiff_subset
  deep := s.across m o
  middle := by rw [s.joint_eq]; exact fun _ hz => s.joint_inside hz
  narrow := by
    rw [s.joint_eq]
    intro z hz
    rcases hz with hz|hz <;> exact (base_bound hz).1.le
  axis := by rw [s.joint_eq]; exact fun _ hz hx => s.axis hz hx
  retained := by
    intro i z hz
    have hj := hz.1.2.1
    rw [s.joint_eq] at hj
    rw [mem_union,s.mem_ends]
    exact s.retained (s.keep_in hz) hj hz.1.2.2 hz.2
  buffer := by
    intro i w hw
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hw
    have hj := hz.1.1.2.1
    rw [s.joint_eq] at hj
    exact Or.inl (s.mem_ends.mpr (s.widened (s.keep_in hz.1) hj hz.2 hz.1.2 hd))
  ends := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨_,hl⟩ := s.mem_ends.mp hz
    obtain ⟨_,hr⟩ := s.mem_ends.mp hw
    exact piece_gap hl hr
  groups := s.groups m o

theorem regions (m : ℝ) (o : Bool) : (s.line m o).gate.Regions :=
  (s.valid m o).regions (s.arm m o false) (s.arm m o true)
    (cover_diff (s.outside_cover m o) (s.hole_cover m o)) (s.hole_cover m o)
    (lineSegment_cover m) (fun k _ => s.base_record m o (tag k))
    (fun i k _ => s.piece_record m o (tag k) i)

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
