module

public import UniqueCFT.Entropy.Loop.TorqueChart
import Mathlib.Tactic.Linarith

/-! A cone running from a pivot to the end of a height strip. Beyond
the terminal height all conditions are empty. Only the pivot and the
end of the internal slit can touch the external measurement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Panel.Chart

open Set MeasureTheory Filter TwoSided

variable {K L : ℝ} {z : ℂ} (c : Chart K)

def sector (L : ℝ) : Set ℂ := {z | 0 < c.x z ∧ c.x z < L ∧ 0 < c.y z ∧ c.y z < c.x z}

def stage (L : ℝ) : Set ℂ := {z | 0 < c.x z ∧ c.x z < L ∧ 0 < c.y z ∧ c.y z < 4*L}

def room (L : ℝ) : Set ℂ := {z | 0 < c.x z ∧ c.x z < 2*L ∧ -L < c.y z ∧ c.y z < 4*L}

def scale (L : ℝ) (z : ℂ) := min (c.x z) (L - c.x z)

def edge (z : ℂ) := 2*c.x z - c.y z

def prior (L : ℝ) : Set ℂ := c.stage L ∩ {z | c.scale L z ≤ 2*c.edge z}

def slot (L : ℝ) : Set ℂ := c.stage L ∩ {z | 2*|c.edge z| < c.scale L z}

theorem sector_stage (L : ℝ) : c.sector L ⊆ c.stage L := by
  rintro z ⟨ha,hb,hc,hd⟩
  exact ⟨ha,hb,hc,by linarith⟩

theorem stage_room (L : ℝ) : c.stage L ⊆ c.room L := by
  rintro z ⟨ha,hb,hc,hd⟩
  exact ⟨ha,by linarith,by linarith,hd⟩

theorem room_window (L : ℝ) : Window (c.room L) := by
  refine ⟨(measurableSet_lt measurable_const c.x_measurable).inter
    ((measurableSet_lt c.x_measurable measurable_const).inter
      ((measurableSet_lt measurable_const c.y_measurable).inter
        (measurableSet_lt c.y_measurable measurable_const))), c.bounded (R := 6*L) ?_⟩
  rintro z ⟨hx,hx',hy,hy'⟩
  have hn : |c.y z| ≤ 4*L := abs_le.mpr ⟨by linarith,hy'.le⟩
  rw [abs_of_pos hx]
  linarith

theorem stage_window (L : ℝ) : Window (c.stage L) :=
  ⟨(measurableSet_lt measurable_const c.x_measurable).inter
    ((measurableSet_lt c.x_measurable measurable_const).inter
      ((measurableSet_lt measurable_const c.y_measurable).inter
        (measurableSet_lt c.y_measurable measurable_const))),
    (c.room_window L).bounded.subset (c.stage_room L)⟩

theorem sector_window (L : ℝ) : Window (c.sector L) :=
  ⟨(measurableSet_lt measurable_const c.x_measurable).inter
    ((measurableSet_lt c.x_measurable measurable_const).inter
      ((measurableSet_lt measurable_const c.y_measurable).inter
        (measurableSet_lt c.y_measurable c.x_measurable))),
    (c.stage_window L).bounded.subset (c.sector_stage L)⟩

theorem sector_prior (L : ℝ) : c.sector L ⊆ c.prior L := by
  intro z hz
  refine ⟨c.sector_stage L hz, ?_⟩
  change min (c.x z) (L-c.x z) ≤ 2*c.edge z
  apply (min_le_left _ _).trans
  rw [edge]
  linarith only [hz.1,hz.2.2.2]

theorem prior_slot (L : ℝ) : Disjoint (c.prior L) (c.slot L) := by
  apply disjoint_left.mpr
  intro z hp hh
  have he : c.scale L z ≤ 2*c.edge z := hp.2
  have hx : 2*|c.edge z| < c.scale L z := hh.2
  linarith only [he,hx,le_abs_self (c.edge z)]

theorem far_prior (hz : z ∈ c.prior L) {w : ℂ}
    (hw : w ∈ c.stage L \ (c.prior L ∪ c.slot L) ∪ (c.room L)ᶜ) :
    c.edge z ≤ 3*(K*‖z-w‖) := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := c.coordinate z w
  obtain ⟨⟨ha,hb,hc,_⟩,_⟩ := hz
  rcases hw with ⟨h,hn⟩ | h
  · have hp : c.edge w ≤ 0 := by
      by_contra! hh
      have h₁ : 2*c.edge w < c.scale L w :=
        lt_of_not_ge fun hv => hn (Or.inl ⟨h,hv⟩)
      rw [←abs_of_pos hh] at h₁
      exact hn (Or.inr ⟨h,h₁⟩)
    unfold edge at hp ⊢
    linarith only [hp,hx',hy]
  unfold edge
  by_contra! hn
  have hk := mul_nonneg c.positive.le (norm_nonneg (z-w))
  exact h ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem prior_separated (L : ℝ) :
    Separated (aperture K) L (c.prior L) (c.stage L \ (c.prior L ∪ c.slot L) ∪ (c.room L)ᶜ) := by
  apply c.separate (d := 2*L)
  intro z hz
  obtain ⟨ha,hb,hc,_⟩ := hz.1
  have he : min (c.x z) (L-c.x z) ≤ 2*c.edge z := hz.2
  have hL := ha.trans hb
  rcases le_total (c.x z) (L-c.x z) with h | h
  · left
    rw [min_eq_left h,edge] at he
    apply c.guard hL (r := 3*c.x z)
    · rw [sub_zero,sub_zero,abs_of_pos ha,abs_of_pos hc]
      linarith
    · linarith
    intro w hw
    have hh := c.far_prior hz hw
    unfold edge at hh
    linarith only [he,hh,ha]
  right
  rw [min_eq_right h] at he
  apply c.guard hL (r := 7*c.edge z)
  · unfold edge at he ⊢
    rw [abs_of_neg (sub_neg.mpr hb),abs_of_neg (by linarith : c.y z - 2*L < 0)]
    linarith
  · rw [edge]
    linarith
  intro w hw
  linarith only [c.far_prior hz hw,mul_nonneg c.positive.le (norm_nonneg (z-w))]

theorem far_slot (hz : z ∈ c.slot L) {w : ℂ} (hw : w ∈ (c.stage L)ᶜ) :
    c.scale L z ≤ K*‖z-w‖ := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := c.coordinate z w
  obtain ⟨⟨ha,hb,_,_⟩,h⟩ := hz
  have h₁ : c.scale L z ≤ c.x z := min_le_left _ _
  have h₂ : c.scale L z ≤ L-c.x z := min_le_right _ _
  have ht := le_abs_self (c.edge z)
  have hu := neg_le_abs (c.edge z)
  change 2*|c.edge z| < c.scale L z at h
  unfold edge at ht hu h
  by_contra! hn
  exact hw ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem slot_separated (L : ℝ) :
    Separated (aperture K) L (c.slot L) (c.stage L)ᶜ := by
  apply c.separate (d := 2*L)
  intro z hz
  obtain ⟨ha,hb,hc,_⟩ := hz.1
  have he : 2*|c.edge z| < min (c.x z) (L-c.x z) := hz.2
  have hl := neg_le_abs (c.edge z)
  have hu := le_abs_self (c.edge z)
  have hL := ha.trans hb
  have hd (w : ℂ) (hw : w ∈ (c.stage L)ᶜ) :
      4*c.scale L z ≤ 32*(K*‖z-w‖) := by
    linarith only [c.far_slot hz hw,mul_nonneg c.positive.le (norm_nonneg (z-w))]
  have ht : 4*c.scale L z ≤ 32*L := by unfold scale; linarith only [min_le_left (c.x z) (L-c.x z),hb,hL]
  unfold edge at he hl hu
  rcases le_total (c.x z) (L-c.x z) with h | h
  · left
    refine c.guard hL ?_ ht hd
    rw [sub_zero,sub_zero,abs_of_pos ha,abs_of_pos hc,scale,min_eq_left h]
    rw [min_eq_left h] at he
    linarith
  right
  refine c.guard hL ?_ ht hd
  rw [scale,min_eq_right h,abs_of_neg (sub_neg.mpr hb)]
  rw [min_eq_right h] at he
  rw [abs_of_neg (by linarith : c.y z - 2*L < 0)]
  linarith

theorem frame (L : ℝ) : Frame (aperture K) L (c.sector L) (c.stage L) (c.room L) :=
  ⟨c.sector_window L,c.stage_window L,c.room_window L,c.sector_stage L,c.stage_room L,
    c.prior L,c.slot L,c.sector_prior L,inter_subset_left,inter_subset_left,c.prior_slot L,
    c.prior_separated L,c.slot_separated L⟩

end UniqueCFT.Entropy.Sweep.Panel.Chart
end
