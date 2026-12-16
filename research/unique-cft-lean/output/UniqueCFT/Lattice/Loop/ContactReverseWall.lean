module

public import UniqueCFT.Lattice.Loop.ContactReverseCollar
public import UniqueCFT.Lattice.Loop.ContactSeam
import Mathlib.Tactic.Linarith

/-! Bounded segments of all coordinate lines, and rims of the
translated disks, cover the level sets used in the two crossings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Narrow

variable {E F : Set ℂ} {f : ℂ → ℝ} {m L ρ r : ℝ} {o b : Bool}

def Wall (E : Set ℂ) : Prop := CurveCover (frontier E ∩ closedBall 0 20)

theorem Wall.inter (h : Wall E) (k : Wall F) : Wall (E ∩ F) := by
  refine (CurveCover.union h k).mono ?_
  intro z hz
  exact (frontier_inter_subset E F hz.1).elim
    (fun he => Or.inl ⟨he.1,hz.2⟩) (fun hf => Or.inr ⟨hf.2,hz.2⟩)

theorem Wall.union (h : Wall E) (k : Wall F) : Wall (E ∪ F) := by
  refine (CurveCover.union h k).mono ?_
  intro z hz
  exact (frontier_union_subset E F hz.1).elim
    (fun he => Or.inl ⟨he.1,hz.2⟩) (fun hf => Or.inr ⟨hf.2,hz.2⟩)

theorem Wall.cover (h : Wall E) (hb : ∀ z ∈ E, ‖z‖ ≤ 20) : CurveCover (frontier E) := by
  have he : E ⊆ closedBall (0:ℂ) 20 := by
    simpa only [subset_def,mem_closedBall,dist_zero_right] using hb
  exact CurveCover.mono h (subset_inter Subset.rfl
    (frontier_subset_closure.trans (closure_minimal he isClosed_closedBall)))

structure Lines (f : ℂ → ℝ) : Prop where
  cont : Continuous f
  level : ∀ c, CurveCover {z | f z = c ∧ ‖z‖ ≤ 20}

theorem Lines.lt (h : Lines f) (c : ℝ) : Wall {z | f z < c} := by
  apply (h.level c).mono
  intro z hz
  refine ⟨frontier_lt_subset_eq h.cont (continuous_const (y := c)) hz.1,?_⟩
  simpa only [mem_closedBall,dist_zero_right] using hz.2

theorem Lines.gt (h : Lines f) (c : ℝ) : Wall {z | c < f z} := by
  apply (h.level c).mono
  intro z hz
  have he : c = f z := frontier_lt_subset_eq (continuous_const (y := c)) h.cont hz.1
  refine ⟨he.symm,?_⟩
  simpa only [mem_closedBall,dist_zero_right] using hz.2

theorem Lines.neg (h : Lines f) : Lines (fun z => -f z) := by
  refine ⟨h.cont.neg,fun c => (h.level (-c)).mono ?_⟩
  exact fun _ hz => ⟨neg_eq_iff_eq_neg.mp hz.1,hz.2⟩

theorem Lines.sign (h : Lines f) (i : Bool) : Lines (fun z => orient i (f z)) := by
  cases i
  · exact h
  exact h.neg

theorem Lines.shift (h : Lines f) (a : ℝ) : Lines (fun z => f z - a) := by
  refine ⟨h.cont.sub continuous_const,fun c => (h.level (c+a)).mono ?_⟩
  exact fun _ hz => ⟨sub_eq_iff_eq_add.mp hz.1,hz.2⟩

theorem Lines.abs (h : Lines f) : Lines (fun z => |f z|) := by
  refine ⟨h.cont.abs,fun c => ((h.level c).union (h.level (-c))).mono ?_⟩
  intro z hz
  obtain ⟨he,hz⟩ := hz
  rcases le_total 0 (f z) with hp|hp
  · exact Or.inl ⟨(abs_of_nonneg hp).symm.trans he,hz⟩
  exact Or.inr ⟨neg_eq_iff_eq_neg.mp ((abs_of_nonpos hp).symm.trans he),hz⟩

theorem lines_side (m : ℝ) : Lines (side m) := ⟨side_continuous m,lineSegment_cover m⟩

theorem lines_height (m : ℝ) (o : Bool) : Lines (height m o) := by
  have hi : Lines (fun z => (rotation (normalFrame m) z).im) := by
    refine ⟨Complex.continuous_im.comp (rotation _).continuous,fun c => ?_⟩
    let f (t : ℝ) := (rotation (normalFrame m)).symm ((t:ℂ) + c*Complex.I)
    have hc : ContDiff ℝ 1 f :=
      (rotation (normalFrame m)).symm.toContinuousLinearEquiv.contDiff.comp
        (Complex.ofRealCLM.contDiff.add contDiff_const)
    refine (CurveCover.smooth (by norm_num : (-20:ℝ) ≤ 20) hc.contDiffOn).mono ?_
    intro z hz
    let w := rotation (normalFrame m) z
    have hw : w.im = c := hz.1
    have hr : |w.re| ≤ 20 :=
      (Complex.abs_re_le_norm w).trans (((rotation (normalFrame m)).norm_map z).trans_le hz.2)
    refine ⟨w.re,abs_le.mp hr,?_⟩
    unfold f
    rw [← hw,Complex.re_add_im]
    exact (rotation (normalFrame m)).symm_apply_apply z
  simpa only [height,radial_eq] using! hi.sign o

theorem lines_high (m L ρ : ℝ) (o b : Bool) : Lines (high m L ρ o b) := by
  cases b
  · exact lines_height m o
  simpa only [high,ite_true,neg_sub] using! ((lines_height m o).shift (L+12*ρ)).neg

theorem frame_cont (m L ρ r : ℝ) (o b : Bool) : Continuous (localFrame m L ρ r o b) :=
  (frame_isometry _ _).continuous

theorem rim_cover (m L ρ r : ℝ) (o : Bool) : CurveCover (rim m L ρ r o) :=
  (outerRim_cover m (level L ρ false) r (face o false)).union
    (outerRim_cover m (level L ρ true) r (face o true))

theorem circle_wall (m L ρ : ℝ) (o b : Bool) (hp : 0 ≤ radius L ρ b) :
    Wall {z | radius L ρ b ^ 2 < side m z ^ 2 + high m L ρ o b z ^ 2} := by
  let R := radius L ρ b
  have he : {z | radius L ρ b ^ 2 < side m z ^ 2 + high m L ρ o b z ^ 2} =
      {z | R < ‖localFrame m L ρ R o b z‖} := by
    ext z
    simp only [mem_ofPred_eq,← sq_lt_sq₀ (show 0 ≤ R from hp) (norm_nonneg _),frame_sq,
      R,sub_self,sub_zero]
  rw [he]
  apply (outerRim_cover m (level L ρ b) R (face o b)).mono
  intro z hz
  have h : R = ‖localFrame m L ρ R o b z‖ :=
    frontier_lt_subset_eq (continuous_const (y := R)) (frame_cont m L ρ R o b).norm hz.1
  exact h.symm

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
