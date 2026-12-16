module

public import UniqueCFT.Entropy.Loop.TorqueCone
import Mathlib.Tactic.Linarith

/-! A panel with fixed endpoints. The active region can be any measurable
piece between the baseline and the tapered, unit-slope roof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Panel.Chart

open Set MeasureTheory Filter

variable {K L : ℝ} {z w : ℂ} (c : Chart K)

def doubleStage (L : ℝ) : Set ℂ :=
  {z | 0 < c.x z ∧ c.x z < L ∧ 0 < c.y z ∧ c.y z < 4*c.scale L z}

def doubleRoom (L : ℝ) : Set ℂ :=
  {z | 0 < c.x z ∧ c.x z < L ∧ -c.scale L z < c.y z ∧ c.y z < 4*c.scale L z}

def inner (L : ℝ) := c.doubleStage L ∩ {z | c.y z ≤ 2*c.scale L z}

def separator (L : ℝ) :=
  c.doubleStage L ∩ {z | 2*c.scale L z < c.y z ∧ c.y z < 3*c.scale L z}

theorem scale_measurable (L : ℝ) : Measurable (c.scale L) :=
  c.x_measurable.min (measurable_const.sub c.x_measurable)

theorem scale_close (L : ℝ) (z w : ℂ) :
    c.scale L z - K*‖z-w‖ ≤ c.scale L w := by
  obtain ⟨⟨ha,hb⟩,_⟩ := c.coordinate z w
  have hx : c.scale L z ≤ c.x z := min_le_left _ _
  have hy : c.scale L z ≤ L-c.x z := min_le_right _ _
  exact le_min (by linarith only [hb,hx]) (by linarith only [ha,hy])

theorem double_nest (L : ℝ) : c.doubleStage L ⊆ c.doubleRoom L := by
  rintro z ⟨ha,hb,hc,hd⟩
  exact ⟨ha,hb,lt_trans (neg_neg_of_pos (lt_min ha (sub_pos.mpr hb))) hc,hd⟩

theorem double_room_window (L : ℝ) : Window (c.doubleRoom L) := by
  refine ⟨(measurableSet_lt measurable_const c.x_measurable).inter
    ((measurableSet_lt c.x_measurable measurable_const).inter
      ((measurableSet_lt (c.scale_measurable L).neg c.y_measurable).inter
        (measurableSet_lt c.y_measurable ((c.scale_measurable L).const_mul _)))),
    c.bounded (R := 5*L) ?_⟩
  rintro z ⟨ha,hb,hc,hd⟩
  have hs : c.scale L z ≤ c.x z := min_le_left _ _
  have hy : |c.y z| ≤ 4*L := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_of_pos ha]
  linarith

theorem double_stage_window (L : ℝ) : Window (c.doubleStage L) :=
  ⟨(measurableSet_lt measurable_const c.x_measurable).inter
    ((measurableSet_lt c.x_measurable measurable_const).inter
      ((measurableSet_lt measurable_const c.y_measurable).inter
        (measurableSet_lt c.y_measurable ((c.scale_measurable L).const_mul _)))),
    (c.double_room_window L).bounded.subset (c.double_nest L)⟩

theorem double_inner_far (hz : z ∈ c.inner L)
    (hw : w ∈ c.doubleStage L \ (c.inner L ∪ c.separator L) ∪ (c.doubleRoom L)ᶜ) :
    c.scale L z ≤ 4*(K*‖z-w‖) := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := c.coordinate z w
  have hk := mul_nonneg c.positive.le (norm_nonneg (z-w))
  have hu := c.scale_close L z w
  have he : c.y z ≤ 2*c.scale L z := hz.2
  have h₁ : c.scale L z ≤ c.x z := min_le_left _ _
  have h₂ : c.scale L z ≤ L-c.x z := min_le_right _ _
  have hp := hz.1.2.2.1
  by_contra! hn
  rcases hw with ⟨hw,hq⟩ | hw
  · have ha : 2*c.scale L w < c.y w := lt_of_not_ge fun h => hq (Or.inl ⟨hw,h⟩)
    exact hq (Or.inr ⟨hw,ha,by linarith only [hu,he,hy,hn]⟩)
  exact hw ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem double_separator_far (hz : z ∈ c.separator L) (hw : w ∈ (c.doubleStage L)ᶜ) :
    c.scale L z ≤ 5*(K*‖z-w‖) := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := c.coordinate z w
  have hk := mul_nonneg c.positive.le (norm_nonneg (z-w))
  have hu := c.scale_close L z w
  have he : 2*c.scale L z < c.y z ∧ c.y z < 3*c.scale L z := hz.2
  have h₁ : c.scale L z ≤ c.x z := min_le_left _ _
  have h₂ : c.scale L z ≤ L-c.x z := min_le_right _ _
  by_contra! hn
  exact hw ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem double_separate {X Y : Set ℂ} (hx : X ⊆ c.doubleStage L)
    (h : ∀ z ∈ X, ∀ w ∈ Y, c.scale L z ≤ 5*(K*‖z-w‖)) :
    Separated (aperture K) L X Y := by
  apply c.separate (d := 0)
  intro z hz
  obtain ⟨ha,hb,hc,hd⟩ := hx hz
  have hL := ha.trans hb
  have h₁ : c.scale L z ≤ c.x z := min_le_left _ _
  have hm : 5*c.scale L z ≤ 32*L := by linarith
  have hh (w) (hw : w ∈ Y) : 5*c.scale L z ≤ 32*(K*‖z-w‖) := by
    linarith only [h z hz w hw,mul_nonneg c.positive.le (norm_nonneg (z-w))]
  rcases le_total (c.x z) (L-c.x z) with he | he
  · left
    refine c.guard hL ?_ hm hh
    rw [sub_zero,sub_zero,abs_of_pos ha,abs_of_pos hc]
    rw [scale,min_eq_left he] at hd ⊢
    linarith
  right
  refine c.guard hL ?_ hm hh
  rw [sub_zero,abs_of_neg (sub_neg.mpr hb),abs_of_pos hc]
  rw [scale,min_eq_right he] at hd ⊢
  linarith

theorem double (L : ℝ) {A : Set ℂ} (ha : Window A)
    (h : ∀ z ∈ A, 0 < c.x z ∧ c.x z < L ∧ 0 < c.y z ∧ c.y z < c.scale L z) :
    Frame (aperture K) L A (c.doubleStage L) (c.doubleRoom L) := by
  have hx : A ⊆ c.doubleStage L := by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h z hz
    exact ⟨h₁,h₂,h₃,by linarith⟩
  refine ⟨ha,c.double_stage_window L,c.double_room_window L,hx,c.double_nest L,
    c.inner L,c.separator L,?_,inter_subset_left,inter_subset_left,?_,?_,?_⟩
  · intro z hz
    obtain ⟨_,_,h₁,h₂⟩ := h z hz
    exact ⟨hx hz,by change c.y z ≤ _; linarith⟩
  · exact Set.disjoint_left.mpr fun _ hp hh => hh.2.1.not_ge hp.2
  · apply c.double_separate inter_subset_left
    intro z hz w hw
    linarith only [c.double_inner_far hz hw,mul_nonneg c.positive.le (norm_nonneg (z-w))]
  exact c.double_separate inter_subset_left fun _ hz _ hw => c.double_separator_far hz hw

end UniqueCFT.Entropy.Sweep.Panel.Chart
end
