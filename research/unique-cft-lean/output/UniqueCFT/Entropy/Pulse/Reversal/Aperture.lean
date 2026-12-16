module

public import UniqueCFT.Entropy.Pulse.TubeFrame
import Mathlib.Tactic.Linarith

/-! The initial and terminal rims admit an open test with the top
and bottom points included. Applying the two tests in opposite frames
leaves only the lateral spacelike inequalities of the arms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

variable {p : Point}

def beyondRim (R : ℝ) (side : Bool) : Set Point :=
  {p | width R p.2.2 < orient side p.2.1 ∧
    ∀ t ∈ Icc (-R) R, spacelike p (rim R side t)}

theorem open_beyondRim (R : ℝ) (side : Bool) : IsOpen (beyondRim R side) :=
  (isOpen_lt (show Continuous (fun p : Point => width R p.2.2) by fun_prop)
    (show Continuous (fun p : Point => orient side p.2.1) by fun_prop)).inter (isOpen_rim_test R side)

theorem beyond_other (hi : p ∈ beyondRim R (!side)) (hu : u ∈ Icc (-R) R) :
    spacelike p (rim R side u) := by
  have hx := hi.1
  have hs := hi.2 u hu
  have hw : 0 ≤ width R p.2.2 := Real.sqrt_nonneg _
  have hy : 0 ≤ width R u := Real.sqrt_nonneg _
  have hp := mul_nonneg (hw.trans hx.le) hy
  cases side <;> simp only [spacelike,rim,Bool.not_false,Bool.not_true,orient_false,
    orient_true] at hs hp ⊢ <;> linarith only [hs,hp]

theorem Speed.sweep_beyond (s : Speed R h τ k) (side : Bool) (ha : a ∈ Ioo 0 (duration h w))
    (hu : u ∈ Icc (-R) R) : sweepPoint R h τ k side w a u ∈ beyondRim R side := by
  obtain ⟨f,hf⟩ := s.sweep_graph side w
  have hv := abs_le.mpr hu
  have hl := (s.position w hv).strictMono ha.1
  rw [s.position_before _ _ (mul_pos s.shoulder s.step).le] at hl
  constructor
  · rw [s.sweep_coordinate _ _ _ hv]
    exact lt_add_of_pos_right _ hl
  intro t ht
  rw [← s.sweep_start side w]
  apply f.separate (hf _ (Ioo_subset_Icc_self ha) _ hu)
    (hf 0 ⟨le_rfl,duration_nonneg s.step.le w⟩ _ ht)
  exact fun he => ha.1.ne' (s.sweep_unique side w hv he).1

def lateral (R h τ k : ℝ) (side : Bool) (w : Path) (p : Point) : Prop :=
  ∀ u ∈ ({-R,R} : Set ℝ), ∀ a ∈ Icc 0 (duration h w),
    spacelike p (sweepPoint R h τ k side w a u)

theorem lateral_reverse (hl : lateral R h τ k true w p) :
    lateral R h τ k false w.reverse ((pathFrame h τ k true w).symm p) := by
  intro u hu a ha
  rw [duration_reverse] at ha
  have ht : duration h w-a ∈ Icc 0 (duration h w) :=
    ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  have he : ∀ x y, spacelike (pathFrame h τ k true w x) (pathFrame h τ k true w y) ↔
      spacelike x y := fun _ _ => move_spacelike _ _ _ _ _
  rw [← he,Homeomorph.apply_symm_apply,reverse_edge_point w hu]
  exact hl u hu _ ht

theorem Speed.outward_of_rims (s : Speed R h τ k) (hu : |p.2.2| < R)
    (hi : p ∈ beyondRim R side)
    (he : (pathFrame h τ k side w).symm p ∈ beyondRim R (!side))
    (hl : lateral R h τ k side w p) :
    p ∈ outward R h τ k side w := by
  rw [outward,arm_eq_rawArm _ _ _ (continuous_pathBend _ _ _ _)
    (continuous_pathDrift _ _ _ _)]
  refine ⟨⟨hu,hi⟩, ?_, ?_⟩
  · have hx := he.1
    have hw : 0 ≤ width R p.2.2 := Real.sqrt_nonneg _
    change width R p.2.2 < orient (!side)
      (p.2.1 + -(orient side (duration h w)) + -(orient side (endBend h τ k w))*p.2.2) at hx
    rw [(trajectory_end k w s.step s.shoulder s.short).1]
    cases side <;> simp only [orient_false,orient_true,Bool.not_true,Bool.not_false] at hx ⊢ <;> linarith only [hx,hw]
  intro z hz
  rcases hz with hz | hz
  · rw [show z.2 = 1 from hz.2,one_mul]
    change spacelike p (sweepPoint R h τ k side w (duration h w) z.1)
    rw [s.sweep_finish]
    have ht := beyond_other he hz.1
    have heq : ∀ x y, spacelike (pathFrame h τ k side w x) (pathFrame h τ k side w y) ↔
        spacelike x y := fun _ _ => move_spacelike _ _ _ _ _
    simpa only [Homeomorph.apply_symm_apply] using (heq _ _).mpr ht
  have hn := duration_nonneg s.step.le w
  exact hl _ hz.1 _ ⟨mul_nonneg hz.2.1 hn,mul_le_of_le_one_left hn hz.2.2⟩

end UniqueCFT.Entropy.Pulse
end
