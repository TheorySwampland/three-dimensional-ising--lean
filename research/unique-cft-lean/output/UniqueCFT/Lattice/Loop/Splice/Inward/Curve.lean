module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Local
public import UniqueCFT.Lattice.Loop.Splice.Curve
public import UniqueCFT.Lattice.Curve.ArmCover
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! Frontiers and disjointness at the local trial. The two straight
boxes may contain their inner edges, which have null area. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Anchor Set Metric Narrow Curve

variable {A B : Set ℂ} {r b s d L : ℝ}

private theorem union_cover (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A ∪ B)) :=
  (ha.union hb).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

private theorem inter_cover (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A ∩ B)) :=
  (ha.union hb).mono ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem stream_cover (hr : 0 < r) (b : ℝ) : CurveCover (frontier (stream r b)) := by
  have he := cover_frame 1 (pole r) ((forward_edge hr b).cover (forward_bounded _ _))
  rw [show Curve.frame 1 (pole r) = (fun z => z-pole r) by funext z; simp [Curve.frame]] at he
  exact he

theorem trail_cover (hr : 0 < r) (b L : ℝ) : CurveCover (frontier (trail r b L)) := by
  have he := cover_frame 1 (pole r) ((backward_edge hr b L).cover (backward_bounded _ _ _))
  rw [show Curve.frame 1 (pole r) = (fun z => z-pole r) by funext z; simp [Curve.frame]] at he
  exact he

theorem apron_cover (s d : ℝ) : CurveCover (frontier (apron s d)) :=
  ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere).frontier_diff
    ((CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere)

theorem ground_cover (hr : 0 < r) (b s d L : ℝ) :
    CurveCover (frontier (ground r b s d L)) :=
  union_cover ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)
    (inter_cover (union_cover (stream_cover hr b) (trail_cover hr b L)) (apron_cover s d))

theorem right_cover (hr : 0 < r) (b s d : ℝ) :
    CurveCover (frontier (right r b s d)) :=
  (stream_cover hr b).frontier_diff ((apron_cover s d).mono frontier_closure_subset)

theorem left_cover (hr : 0 < r) (b s d L : ℝ) :
    CurveCover (frontier (left r b s d L)) :=
  (trail_cover hr b L).frontier_diff ((apron_cover s d).mono frontier_closure_subset)

private theorem from_cover (ha : CurveCover (frontier A)) : Edge A :=
  fun _ => ha.mono fun _ h => h.1

private theorem horizontal (c : ℝ) : Edge {z : ℂ | |z.im| < c} := by
  refine Edge.lt Complex.continuous_im.abs continuous_const ?_
  intro R
  apply ((level_im c R).union (level_im (-c) R)).mono
  rintro z ⟨hz,hr⟩
  rcases le_total 0 z.im with he|he
  · exact Or.inl ⟨(abs_of_nonneg he).symm.trans hz,hr⟩
  exact Or.inr ⟨by rw [← hz,abs_of_nonpos he,neg_neg],hr⟩

private theorem column (c : ℝ) : Edge {z : ℂ | |z.re| < c} := by
  refine Edge.lt Complex.continuous_re.abs continuous_const ?_
  intro R
  apply ((level_re c R).union (level_re (-c) R)).mono
  rintro z ⟨hz,hr⟩
  rcases le_total 0 z.re with he|he
  · exact Or.inl ⟨(abs_of_nonneg he).symm.trans hz,hr⟩
  exact Or.inr ⟨by rw [← hz,abs_of_nonpos he,neg_neg],hr⟩

private theorem facing (i : Bool) (c R : ℝ) :
    CurveCover {z : ℂ | orient i z.re = c ∧ ‖z‖ ≤ R} := by
  cases i
  · exact level_re c R
  exact (level_re (-c) R).mono fun _ hz => ⟨neg_eq_iff_eq_neg.mp hz.1,hz.2⟩

private theorem cont_face (i : Bool) : Continuous fun z : ℂ => orient i z.re := by
  cases i
  · exact Complex.continuous_re
  exact Complex.continuous_re.neg

namespace Track
variable (p : Track)

theorem center_cover : CurveCover (frontier p.center) := ground_cover p.rad _ _ _ _

theorem addition_cover (i : Bool) : CurveCover (frontier (p.addition i)) := by
  cases i
  · exact right_cover p.rad _ _ _
  exact left_cover p.rad _ _ _ _

theorem core_cover : CurveCover (frontier p.core) := by
  have hu : Edge {z : ℂ | p.r-p.ρ < dist z (pole p.r)} :=
    Edge.reverse (continuous_id.dist continuous_const) continuous_const
      (fun _ => (CurveCover.sphere _ _).mono fun _ hz => hz.1)
  exact ((from_cover p.center_cover).inter
    ((column (p.ρ/2)).inter ((horizontal (4*p.ρ)).inter hu))).cover
      ((placed p.rad p.b p.s p.d p.L).base_bound.subset (fun _ hz => hz.1))

theorem flank_bound (i : Bool) {z : ℂ} (hz : z ∈ p.flank i) : ‖z‖ ≤ 6*p.ρ := by
  have hm := (abs_orient i z.re).symm.trans (abs_of_pos hz.2.1)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hm,hz.1,hz.2.2.1])

theorem flank_cover (i : Bool) : CurveCover (frontier (p.flank i)) := by
  have hv : Edge {z : ℂ | p.ρ/2 ≤ orient i z.re} := by
    intro R
    refine (facing i (p.ρ/2) R).mono fun _ hz => ⟨?_,hz.2⟩
    exact (frontier_le_subset_eq continuous_const (cont_face i) hz.1).symm
  exact ((horizontal (4*p.ρ)).inter
    ((Edge.reverse (cont_face i) continuous_const (facing i 0)).inter
      ((Edge.lt (cont_face i) continuous_const (facing i (2*p.ρ))).inter
        (hv.union (from_cover (p.addition_cover i)))))).cover
          (isBounded_iff_forall_norm_le.mpr ⟨6*p.ρ,fun _ hz => p.flank_bound i hz⟩)

theorem flank_disjoint (i : Bool) : Disjoint (p.flank i) p.core := by
  refine disjoint_left.mpr fun z hz hc => ?_
  have ht : z ∈ p.addition i := hz.2.2.2.resolve_left
    (((le_abs_self _).trans_eq (abs_orient i z.re)).trans_lt hc.2.1).not_ge
  have hw := placed p.rad p.b p.s p.d p.L
  cases i
  · exact disjoint_left.mp hw.base_left hc.1 ht
  exact disjoint_left.mp hw.base_right hc.1 ht

end Track
end UniqueCFT.Entropy.Sweep.Splice.Inward
end
