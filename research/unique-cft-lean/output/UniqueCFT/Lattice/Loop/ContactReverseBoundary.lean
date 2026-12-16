module

public import UniqueCFT.Lattice.Loop.ContactReverseWall
import Mathlib.Tactic.Linarith

/-! Boundary control before and after taking the open exterior of
the bridge. Only the two arms and the conditioning component need
a global bound in the initial frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Narrow Bornology Reverse

variable {m L ρ r : ℝ} {o i b : Bool} {z : ℂ} {E F : Set ℂ}

namespace Reverse

theorem cover_union (he : CurveCover (frontier E)) (hf : CurveCover (frontier F)) :
    CurveCover (frontier (E ∪ F)) :=
  (he.union hf).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem cover_diff (he : CurveCover (frontier E)) (hf : CurveCover (frontier F)) :
    CurveCover (frontier (E \ F)) := by
  have hh : CurveCover (frontier Fᶜ) := by rwa [frontier_compl]
  exact (he.union hh).mono ((frontier_inter_subset E Fᶜ).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem provisional (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0<ρ) (hs : 200*ρ≤1/32) :
    Size L ρ (ρ/200) := ⟨hL,hρ,hs,by linarith only [hρ],by linarith⟩

namespace Size
variable (s : Size L ρ r)

include s

theorem in_bound (hz : z ∈ box m L ρ o) : ‖z‖ ≤ 20 :=
  by linarith only [s.bound hz,s.positive]

theorem whole_bound (hz : z ∈ whole m L ρ o) : ‖z‖ ≤ 20 := s.in_bound (s.whole_in hz)

theorem initial (m : ℝ) (o : Bool) : CurveCover (frontier (innerBase m L ρ o)) := by
  have h₁ := circle_wall m L ρ o false (by linarith only [s.lower false,s.pos])
  have h₂ := circle_wall m L ρ o true (by linarith only [s.lower true,s.pos])
  have h₃ := ((lines_side m).abs.lt (ρ/2)).inter
    ((((lines_height m o).shift L).abs.lt (4*ρ)).inter (h₁.inter h₂))
  simp only [radius,high,ite_true,Bool.false_eq_true,ite_false,
    sub_sq_comm (L+12*ρ)] at h₃
  exact h₃.cover fun _ hz => s.whole_bound (inner_whole hz)

theorem arm (m : ℝ) (o i : Bool) : CurveCover (frontier (innerPiece m L ρ o i)) := by
  have hh := (lines_side m).sign i
  exact ((hh.gt (ρ/2)).inter ((hh.lt (2*ρ)).inter
    (((lines_height m o).shift L).abs.lt (4*ρ)))).cover fun _ hz =>
      s.whole_bound (piece_whole hz)

theorem whole_cover (m : ℝ) (o : Bool) : CurveCover (frontier (whole m L ρ o)) :=
  cover_union (cover_union (s.arm m o false) (s.initial m o)) (s.arm m o true)

theorem outside_cover (m : ℝ) (o : Bool) : CurveCover (frontier (outside m L ρ o)) := by
  rw [outside,frontier_compl]
  exact (s.whole_cover m o).mono frontier_closure_subset

theorem collar_cover (m : ℝ) (o : Bool) : CurveCover (frontier (collar m L ρ r o)) := by
  have hx := (lines_side m).abs
  have hy := ((lines_height m o).shift L).abs
  have ha (b : Bool) := (lines_high m L ρ o b).gt (radius L ρ b-r-δ r)
  have he : collar m L ρ r o =
      box m L ρ o ∩ ({z | 3*r/2 < |side m z|} ∪
        ({z | radius L ρ false-r-δ r < high m L ρ o false z} ∩
        {z | radius L ρ true-r-δ r < high m L ρ o true z})) := by
    ext z
    simp only [collar,mem_ofPred_eq,mem_inter_iff,mem_union,Bool.forall_bool]
  rw [he]
  exact (((hx.lt (3*ρ)).inter (hy.lt (5*ρ))).inter ((hx.gt (3*r/2)).union
    ((ha false).inter (ha true)))).cover fun _ hz => s.in_bound hz.1

theorem base_record (m : ℝ) (o b : Bool) :
    CurveCover (frontier (base m L ρ r o b)) ∧ IsBounded (base m L ρ r o b) := by
  refine ⟨(outerRim_cover m (level L ρ b) r (face o b)).mono ?_,
    isBounded_iff_forall_norm_le.mpr ⟨20,fun _ hz => s.in_bound (s.base_box hz)⟩⟩
  intro z hz
  have he : base m L ρ r o b = {z | ‖localFrame m L ρ r o b z‖ < r} := Set.ext fun _ => mem_base
  rw [he] at hz
  exact frontier_lt_subset_eq (frame_cont m L ρ r o b).norm (continuous_const (y := r)) hz

theorem piece_bound (hz : z ∈ piece m L ρ r o b i) : ‖z‖ ≤ 20 := by
  apply s.in_bound (m := m) (o := o)
  have hh := hz.2.2.1
  refine ⟨?_,?_⟩
  · rw [← abs_orient i,abs_of_pos hz.1]
    linarith only [hz.2.1,s.rad,s.thin]
  cases b <;> simp only [high,radius,ite_true,Bool.false_eq_true,ite_false] at hh <;>
    exact abs_lt.mpr (by constructor <;> linarith only [(abs_lt.mp hh).1,
      (abs_lt.mp hh).2,s.rad,s.thin])

theorem piece_record (m : ℝ) (o b i : Bool) :
    CurveCover (frontier (piece m L ρ r o b i)) ∧ IsBounded (piece m L ρ r o b i) := by
  have hs := (lines_side m).sign i
  have hy := ((lines_high m L ρ o b).shift (radius L ρ b-r)).abs
  have hc : Wall {z | r < ‖localFrame m L ρ r o b z‖} := by
    apply (outerRim_cover m (level L ρ b) r (face o b)).mono
    intro z hz
    have he : r = ‖localFrame m L ρ r o b z‖ :=
      frontier_lt_subset_eq (continuous_const (y := r)) (frame_cont m L ρ r o b).norm hz.1
    exact he.symm
  exact ⟨((hs.gt 0).inter ((hs.lt (3*r)).inter ((hy.lt r).inter hc))).cover
      fun _ hz => s.piece_bound hz,
    isBounded_iff_forall_norm_le.mpr ⟨20,fun _ hz => s.piece_bound hz⟩⟩

theorem hole_cover (m : ℝ) (o : Bool) : CurveCover (frontier (hole m L ρ r o)) :=
  cover_diff (s.outside_cover m o) (cover_union (s.collar_cover m o)
    (cover_union (s.base_record m o false).1 (s.base_record m o true).1))

end Size
end Reverse

variable (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0<ρ) (hs : 200*ρ≤1/32)
include hL hρ hs

theorem innerBase_cover (o : Bool) : CurveCover (frontier (innerBase m L ρ o)) :=
  (provisional hL hρ hs).initial _ _

theorem innerPiece_cover (o i : Bool) : CurveCover (frontier (innerPiece m L ρ o i)) :=
  (provisional hL hρ hs).arm _ _ _

theorem innerBase_bounded (o : Bool) : IsBounded (innerBase m L ρ o) :=
  isBounded_iff_forall_norm_le.mpr ⟨20,fun _ hz =>
    (provisional hL hρ hs).whole_bound (inner_whole hz)⟩

theorem innerPiece_bounded (o i : Bool) : IsBounded (innerPiece m L ρ o i) :=
  isBounded_iff_forall_norm_le.mpr ⟨20,fun _ hz =>
    (provisional hL hρ hs).whole_bound (piece_whole hz)⟩

end UniqueCFT.Entropy.Sweep.ArcLoop
end
