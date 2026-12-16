module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Plan
public import UniqueCFT.Lattice.Loop.ContactRegion
public import UniqueCFT.Lattice.Curve.Flex
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! All cut levels consist of pieces of four straight lines. The
same boundary estimates hold when the two transverse levels move. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Narrow Curve Bornology

variable (p : Track) {a b : ℝ}

theorem across_level (c R : ℝ) : CurveCover {z | p.across z = c ∧ ‖z‖ ≤ R} := by
  let f (y : ℝ) : ℂ := ((2*p.b*(y+p.r)-c/p.c : ℝ):ℂ) + y*Complex.I
  have hc : ContDiff ℝ 1 f := by
    unfold f
    have hg : ContDiff ℝ 1 (fun y : ℝ => 2*p.b*(y+p.r)-c/p.c) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hg).add
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  apply (CurveCover.smooth (neg_le_self (abs_nonneg R)) hc.contDiffOn).mono
  rintro z ⟨hz,hn⟩
  have hi := (Complex.abs_im_le_norm z).trans (hn.trans (le_abs_self R))
  have he : 2*p.b*(z.im+p.r)-c/p.c = z.re := by
    rw [p.across_eq] at hz
    rw [← hz,mul_div_cancel_left₀ _ p.c_pos.ne',sub_sub_cancel]
  exact ⟨z.im,abs_le.mp hi,by unfold f; rw [he,Complex.re_add_im]⟩

theorem level_axis (c : ℝ) : CurveCover {z | p.plan.x z = c ∧ ‖z‖ ≤ p.plan.R} := by
  let h := p.b*p.r-c
  refine (((level_re c p.plan.R).union (p.across_level c p.plan.R)).union
    ((level_im h p.plan.R).union (level_im (-h) p.plan.R))).mono ?_
  rintro z ⟨hz,ht⟩
  change min (min z.re (p.across z)) (p.b*p.r-|z.im|) = c at hz
  rcases min_choice (min z.re (p.across z)) (p.b*p.r-|z.im|) with he|he
  · rcases min_choice z.re (p.across z) with hf|hf
    · exact Or.inl (Or.inl ⟨hf.symm.trans (he.symm.trans hz),ht⟩)
    exact Or.inl (Or.inr ⟨hf.symm.trans (he.symm.trans hz),ht⟩)
  have hu : |z.im| = h := by unfold h; linarith only [he,hz]
  rcases le_total 0 z.im with hv|hv
  · exact Or.inr (Or.inl ⟨(abs_of_nonneg hv).symm.trans hu,ht⟩)
  rw [abs_of_nonpos hv] at hu
  exact Or.inr (Or.inr ⟨neg_eq_iff_eq_neg.mp hu,ht⟩)

theorem ring_cover : CurveCover p.plan.seam := by
  let v := (rotation p.axis).symm p.offset
  refine (CurveCover.sphere v p.ρ).mono ?_
  intro z hz
  rw [mem_sphere,← (frame_isometry p.axis p.offset).dist_eq,
    show Curve.frame p.axis p.offset v = 0 by simp [Curve.frame,v]]
  exact hz

theorem pad_record : CurveCover (frontier p.pad) ∧ IsBounded p.pad := by
  rw [pad,localFrame,frame_disk]
  exact ⟨(CurveCover.sphere _ _).mono frontier_ball_subset_sphere,isBounded_ball⟩

theorem hole_cover : CurveCover (frontier p.hole) :=
  ((CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere).frontier_diff p.pad_record.1

theorem finger_record (i : Bool) :
    CurveCover (frontier (p.finger i)) ∧ IsBounded (p.finger i) := by
  have hs : 0 ≤ 3*p.ρ := by linarith only [p.size]
  cases i
  · exact ⟨cover_left _ _ hs,(frame_window _ _ (window_openWing _ _ _)).bounded⟩
  exact ⟨cover_right _ _ hs,(frame_window _ _ (window_openWing _ _ _)).bounded⟩

theorem base_record (k : ℕ) :
    CurveCover (frontier (p.plan.base k)) ∧ IsBounded (p.plan.base k) := by
  change CurveCover (frontier (p.base k)) ∧ IsBounded (p.base k)
  rw [base]
  split
  · exact ⟨p.core_cover,(placed p.rad p.b p.s p.d p.L).base_bound.subset (fun _ hz => hz.1)⟩
  exact p.pad_record

theorem piece_record (i : Bool) (k : ℕ) :
    CurveCover (frontier (p.plan.piece i k)) ∧ IsBounded (p.plan.piece i k) := by
  change CurveCover (frontier (p.piece i k)) ∧ IsBounded (p.piece i k)
  rw [piece]
  split
  · exact ⟨p.flank_cover i,isBounded_iff_forall_norm_le.mpr ⟨6*p.ρ,fun _ hz =>
      p.flank_bound i hz⟩⟩
  exact p.finger_record i

theorem regions (h : p.plan.Valid) : p.plan.gate.Regions :=
  h.regions (p.addition_cover false) (p.addition_cover true)
    (p.center_cover.frontier_diff p.hole_cover) p.hole_cover p.level_axis
    (fun k _ => p.base_record k) (fun i k _ => p.piece_record i k)

theorem flex_regions (H : p.plan.Bend a b) (h : (p.plan.flex H).Valid) :
    (p.plan.flex H).gate.Regions :=
  h.regions (p.addition_cover false) (p.addition_cover true)
    (p.center_cover.frontier_diff p.hole_cover) p.hole_cover (H.level p.level_axis)
    (fun k _ => p.base_record k) (fun i k _ => p.piece_record i k)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
