module

public import UniqueCFT.Entropy.Contact.Region
import Mathlib.Tactic.Linarith

/-! Two cuts of a straight tube, made on either side of the middle
segment. The geometry is expressed using open arms and open disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Metric Set
variable {r x u v w : ℝ}

/-- Open disk centered at x on the horizontal path. -/
def diskAt (r x : ℝ) := ball (x : ℂ) r

/-- Open left arm ending at x. -/
def leftAt (r x u : ℝ) := tube r (x-u) x \ closedBall (x : ℂ) r

/-- Open right arm starting at x. -/
def rightAt (r x v : ℝ) := tube r x (x+v) \ closedBall (x : ℂ) r

@[simp] theorem diskAt_zero (r : ℝ) : diskAt r 0 = ball 0 r := by simp [diskAt]
@[simp] theorem leftAt_zero (r u : ℝ) : leftAt r 0 u = leftArm r u := by
  simp [leftAt,leftArm,openWing]
@[simp] theorem rightAt_zero (r v : ℝ) : rightAt r 0 v = rightArm r v := by
  simp [rightAt,rightArm,openWing]

theorem isOpen_tube (r a b : ℝ) : IsOpen (tube r a b) := by
  have hc := (continuous_chord r).comp Complex.continuous_im
  exact (isOpen_lt Complex.continuous_im.abs continuous_const).inter
    ((isOpen_lt (continuous_const.sub hc) Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re (continuous_const.add hc)))

theorem isOpen_leftAt (r x u : ℝ) : IsOpen (leftAt r x u) :=
  (isOpen_tube _ _ _).sdiff isClosed_closedBall

theorem isOpen_rightAt (r x v : ℝ) : IsOpen (rightAt r x v) :=
  (isOpen_tube _ _ _).sdiff isClosed_closedBall

theorem disjoint_left_disk (r x u : ℝ) : Disjoint (leftAt r x u) (diskAt r x) :=
  Set.disjoint_left.mpr fun _ hz hd => hz.2 (ball_subset_closedBall hd)

theorem disjoint_disk_right (r x v : ℝ) : Disjoint (diskAt r x) (rightAt r x v) :=
  Set.disjoint_left.mpr fun _ hd hz => hz.2 (ball_subset_closedBall hd)

theorem disjoint_left_tube (r x : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Disjoint (leftAt r x u) (tube r x (x+v)) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz,hn⟩ ht
  have he := Set.mem_inter hz ht
  rw [tube_inter (sub_le_self _ hu) (le_add_of_nonneg_right hv),tube_singleton] at he
  exact hn (ball_subset_closedBall he)

theorem disjoint_tube_right (r x : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Disjoint (tube r (x-u) x) (rightAt r x v) := by
  rw [Set.disjoint_left]
  rintro z ht ⟨hz,hn⟩
  have he := Set.mem_inter ht hz
  rw [tube_inter (sub_le_self _ hu) (le_add_of_nonneg_right hv),tube_singleton] at he
  exact hn (ball_subset_closedBall he)

theorem disjoint_left_right (r x : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Disjoint (leftAt r x u) (rightAt r x v) :=
  (disjoint_left_tube r x hu hv).mono_right sdiff_subset

theorem disjoint_right_pair (r x : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Disjoint (rightAt r x v) (rightAt r (x+v) w) := by
  have he := disjoint_tube_right r (x+v) hv hw
  rw [add_sub_cancel_right] at he
  exact he.mono_left sdiff_subset

theorem disjoint_left_pair (r x : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Disjoint (leftAt r (x+v) v) (leftAt r x u) := by
  unfold leftAt
  rw [add_sub_cancel_right]
  exact (disjoint_left_tube r x hu hv).symm.mono_left sdiff_subset

theorem rightAt_shift_subset (r x w : ℝ) (hv : 0 ≤ v) :
    rightAt r (x+v) w ⊆ rightAt r x (v+w) := by
  intro z hz
  have ht : tube r (x+v) (x+v+w) ⊆ tube r x (x+(v+w)) :=
    tube_mono (le_add_of_nonneg_right hv) (by linarith) _
  refine ⟨ht hz.1,?_⟩
  intro hclosed
  have hinside : z ∈ ball ((x+v : ℝ) : ℂ) r := by
    rw [← tube_singleton]
    have hx := mem_closedBall.mp hclosed
    have h₁ := hz.1
    rw [dist_eq_norm] at hx
    obtain ⟨hy,hl,_⟩ := mem_tube.mp h₁
    have hc : |z.re - x| ≤ chord r z.im := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      have ht := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx)).mpr hx
      rw [Complex.sq_norm, Complex.normSq_apply] at ht
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at ht
      linarith only [ht]
    rcases hv.eq_or_lt with h | h
    · subst v
      rw [add_zero] at *
      exact (hz.2 hclosed).elim
    · exact ⟨hy,hl,by linarith [(abs_le.mp hc).2]⟩
  exact hz.2 (ball_subset_closedBall hinside)

end UniqueCFT.Entropy.Sweep
end
