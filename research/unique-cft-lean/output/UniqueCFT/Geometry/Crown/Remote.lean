module

public import UniqueCFT.Geometry.Crown.Band
import Mathlib.Tactic.Linarith

/-! Remote pieces and the two surviving endpoint groups. The guards
are confined to the original endpoint neighborhoods enlarged by δ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Metric
variable {g : Layout} {i j : Bool} {z w : ℂ}

theorem outside_band (h : z ∈ g.keep i \ (g.band i true ∪ g.band i false)) :
    g.depth i z < 5*g.d/4 := by
  obtain ⟨⟨hw,j,hj⟩,he⟩ := h
  refine lt_of_not_ge fun hh => he ?_
  rw [depth,← close_offset hj] at hh
  have hb : z ∈ g.band i j := ⟨hw,hj,hh⟩
  cases j
  · exact Or.inr hb
  · exact Or.inl hb

theorem far_depth (h : z ∈ g.wing i \ g.keep i) :
    (3*g.d/2 < g.depth i z ∧ (i = false → -(3*g.d/2) ≤ z.im)) ∨ (i = true ∧ z.im < -4*g.d) := by
  have he (hy : -(3*g.d/2) ≤ z.im) : 3*g.d/2 < |(|z.re|-g.X)| :=
    lt_of_not_ge fun hx => h.2 (keep_of_close h.1 hx hy)
  cases i
  · obtain ⟨hx,hy⟩ := inner_location h.1
    have ho := he hy
    rw [abs_of_nonpos (sub_nonpos.mpr hx)] at ho
    exact Or.inl ⟨ho,fun _ => hy⟩
  · rcases outer_location h.1 with hx|hy|⟨hy,hx⟩
    · exact Or.inl ⟨by change _ < |z.re|-g.X; linarith only [hx,g.d_pos],by simp⟩
    · exact Or.inr ⟨rfl,hy⟩
    · rcases lt_abs.mp (he hy) with ho|ho
      · exact Or.inl ⟨ho,fun _ => hy⟩
      · linarith only [hx,ho,g.d_pos]

theorem far_separated (g : Layout) (i : Bool) :
    g.Separated (g.wing i \ g.keep i)
      ((g.keep i \ (g.band i true ∪ g.band i false)) ∪ g.wing (!i) ∪ g.joint) := by
  intro z hz
  refine ⟨wing_bound hz.1,fun w hw => ?_⟩
  rcases far_depth hz with ⟨hd,hy⟩|⟨rfl,hy⟩
  · rcases hw with (h|h)|h
    · linarith only [hd,outside_band h,(abs_le.mp (g.depth_dist i z w)).2,g.thin,g.d_pos]
    · cases i
      · exact away_opposite (i := false) (by linarith only [hd,g.d_pos])
          (by linarith only [hy rfl,g.d_pos]) (Or.inl h)
      · have hh : g.depth true w ≤ 0 := sub_nonpos.mpr (inner_location h).1
        linarith only [hd,hh,(abs_le.mp (g.depth_dist true z w)).2,g.thin,g.d_pos]
    · have hh : g.depth i w ≤ 9*g.d/8 := (axis_le i _).trans (joint_location h).1.le
      linarith only [hd,hh,(abs_le.mp (g.depth_dist i z w)).2,g.thin,g.d_pos]
  · have he : -(2*g.d) < w.im := by
      rcases hw with (h|h)|h
      · linarith only [(keep_location h.1).2.1,g.d_pos]
      · linarith only [(inner_location h).2,g.d_pos]
      · linarith only [(joint_location h).2.1]
    linarith only [he,hy,(abs_le.mp (im_dist z w)).1,g.thin,g.d_pos]

theorem retained_location (h : z ∈ g.keep i ∪ g.guard i) :
    |(|z.re| - g.X)| ≤ 8*g.d/5 ∧ -(8*g.d/5) ≤ z.im ∧ z.im ≤ g.d/3 := by
  rcases h with hk|⟨_,j,w,hw,he⟩
  · obtain ⟨hx,hy,hz⟩ := keep_location hk
    exact ⟨by linarith only [hx,g.d_pos],by linarith only [hy,g.d_pos],
      by linarith only [hz,g.d_pos]⟩
  · obtain ⟨hx,hy,hz⟩ := keep_location (g.band_keep i j hw)
    have hh := (abs_sub_abs_le_abs_sub _ _).trans (g.horizontal_diff z w)
    obtain ⟨hl,hr⟩ := abs_le.mp (im_dist z w)
    exact ⟨by linarith only [hx,hh,he,g.thin,g.d_pos],
      by linarith only [hy,hl,he,g.thin,g.d_pos],
      by linarith only [hz,hr,he,g.thin,g.d_pos]⟩

theorem retained_split (g : Layout) (i : Bool) :
    g.keep i ∪ g.guard i = g.endWing i true ∪ g.endWing i false := by
  ext z
  constructor
  · intro h
    have hx := (abs_le.mp (retained_location h).1).1
    obtain ⟨j,hj⟩ := axis_choice z.re
    have he : z ∈ g.endWing i j := ⟨h,by linarith only [hx,hj,g.wide,g.d_pos]⟩
    cases j
    · exact Or.inr he
    · exact Or.inl he
  · exact fun h => h.elim (fun h => h.1) (fun h => h.1)

theorem group_location (h : z ∈ g.group j) :
    g.X-2*g.d ≤ axis j z.re ∧ ‖z‖ ≤ 2*g.R := by
  have he {i : Bool} (hk : z ∈ g.endWing i j) :
      g.X-2*g.d ≤ axis j z.re ∧ ‖z‖ ≤ 2*g.R := by
    rw [axis_pos hk.2]
    exact ⟨by linarith only [(abs_le.mp (retained_location hk.1).1).1,g.d_pos],
      hk.1.elim (fun h => wing_bound h.1) guard_bound⟩
  rcases h with (hh|hd)|hh
  · exact he hh
  · have ho := (abs_lt.mp (disk_offset hd)).1
    rw [offset] at ho
    refine ⟨by linarith only [ho,g.d_pos],(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    obtain ⟨hx,hy,hz⟩ := disk_location hd
    have hi : |z.im| ≤ 2*g.d :=
      abs_le.mpr ⟨by linarith only [hy],by linarith only [hz,g.d_pos]⟩
    linarith only [(abs_lt.mp hx).2,hi,g.d_pos,g.X_pos,g.room]
  · exact he hh

theorem group_separated (g : Layout) : g.Separated (g.group true) (g.group false) := by
  intro z hz
  refine ⟨(group_location hz).2,fun w hw => ?_⟩
  have hr : g.X-2*g.d ≤ z.re := (group_location hz).1
  have hl : g.X-2*g.d ≤ -w.re := (group_location hw).1
  linarith only [hr,hl,(abs_le.mp (re_dist z w)).2,g.wide,g.thin,g.d_pos]

end UniqueCFT.Geometry.Crown.Layout
end
