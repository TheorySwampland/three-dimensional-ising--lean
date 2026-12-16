module

public import UniqueCFT.Geometry.Crown.Separation
import Mathlib.Tactic.Linarith

/-! Redistribute all unremoved conditioning points outside the disks
between the inner and outer wings. The discarded part of the outer
wing lies either deep below the opening or far to one side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Metric
variable {g : Layout} {U B V : Set ℂ} {i j : Bool} {z w : ℂ}

theorem wings_disjoint (g : Layout) (i : Bool) : Disjoint (g.wing i) (g.wing (!i)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  cases i
  · exact (show ¬g.middle z from hw.2.2.2) hz.2.2.2
  · exact (show ¬g.middle z from hz.2.2.2) hw.2.2.2

theorem wing_joint (g : Layout) (i : Bool) : Disjoint (g.wing i) g.joint :=
  Set.disjoint_left.mpr fun _ h => h.2.1

theorem Split.inlet (h : g.Split U B V) : U ⊆ g.wing false := by
  intro z hz
  obtain ⟨hx,hy⟩ := h.upper z hz
  have hb : z ∉ B := Set.disjoint_left.mp h.left hz
  refine ⟨h.cover (.inl (.inl hz)), fun hj => hb (h.joints hj),
    fun ho => hb (h.patch (g.opening_patch ho)), ?_⟩
  change g.middle z
  refine ⟨by linarith only [g.d_pos,hy],fun j => ?_⟩
  have hi := (axis_le j z.re).trans hx
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos g.c_pos.le (sub_nonpos.mpr hi)).trans
    (mul_nonneg g.sine hy))

theorem middle_offset (h : z ∈ g.envelope) (hm : g.middle z) (j : Bool) :
    g.offset j z ≤ 0 := by
  rw [g.offset_eq]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos g.c_pos.le (hm.2 j))
    (mul_nonpos_of_nonneg_of_nonpos g.sine (above_neg h j).le)

theorem middle_re (h : z ∈ g.envelope) (hm : g.middle z) : |z.re| ≤ g.X := by
  obtain ⟨j,hj⟩ := axis_choice z.re
  rw [← hj]
  exact sub_nonpos.mp (middle_offset h hm j)

theorem Split.outlet (h : g.Split U B V) : V ⊆ g.wing true := by
  intro z hz
  have hb : z ∉ B := Set.disjoint_left.mp h.right hz
  have he := h.cover (.inr hz)
  refine ⟨he,fun hj => hb (h.joints hj),fun ho => hb (h.patch (g.opening_patch ho)), ?_⟩
  change ¬g.middle z
  intro hm
  rcases h.outer z hz with hx|hy
  · exact hx.not_ge (middle_re he hm)
  · linarith only [hy,hm.1,g.d_pos]

theorem Split.remaining (h : g.Split U B V) :
    B \ g.opening ⊆ g.wing false ∪ g.wing true ∪ g.joint := by
  rintro z ⟨hz,ho⟩
  by_cases hj : z ∈ g.joint
  · exact Or.inr hj
  have he := h.cover (.inl (.inr hz))
  left
  by_cases hm : g.middle z
  · exact Or.inl ⟨he,hj,ho,hm⟩
  · exact Or.inr ⟨he,hj,ho,hm⟩

theorem Split.bridge (h : g.Split U B V) : g.joint ⊆ B \ g.opening :=
  fun _ hj => ⟨h.joints hj, fun ho => ho.2.2.2 hj⟩

theorem wing_bound (h : z ∈ g.wing i) : ‖z‖ ≤ 2*g.R := by
  linarith only [h.1.1,norm_nonneg z]

theorem inner_location (h : z ∈ g.wing false) :
    |z.re| ≤ g.X ∧ -(3*g.d/2) ≤ z.im := by
  have hm : g.middle z := h.2.2.2
  exact ⟨middle_re h.1 hm, hm.1⟩

theorem outer_location (h : z ∈ g.wing true) :
    g.X+3*g.d < |z.re| ∨ z.im < -4*g.d ∨
      (-(3*g.d/2) ≤ z.im ∧ g.X - g.d/4 < |z.re|) := by
  rcases lt_or_ge (g.X+3*g.d) |z.re| with hx|hx
  · exact Or.inl hx
  rcases lt_or_ge z.im (-4*g.d) with hy|hy
  · exact Or.inr (.inl hy)
  have ht : -(3*g.d/2) ≤ z.im := le_of_not_gt fun hm =>
    h.2.2.1 ⟨hx,hy,hm,h.2.1⟩
  refine Or.inr (.inr ⟨ht,?_⟩)
  by_contra! hu
  apply (show ¬g.middle z from h.2.2.2)
  refine ⟨ht,fun j => ?_⟩
  have h₁ : g.offset j z ≤ -(g.d/4) := by
    rw [offset]
    linarith only [axis_le j z.re,hu]
  have h₂ := mul_le_mul_of_nonneg_left h₁ g.c_pos.le
  have h₃ := mul_le_mul_of_nonneg_left ht g.sine
  rw [along]
  linarith only [h₂,h₃,g.sd,mul_le_mul_of_nonneg_right g.cosine g.d_pos.le,g.d_pos]

theorem keep_location (h : z ∈ g.keep i) :
    |(|z.re| - g.X)| ≤ 3*g.d/2 ∧ -(3*g.d/2) ≤ z.im ∧ z.im < g.d/4 := by
  obtain ⟨hw,j,hj⟩ := h
  exact ⟨by rw [← close_offset hj]; exact hj.2,hj.1,close_upper hw.1 hj⟩

theorem keep_of_close (h : z ∈ g.wing i) (hx : |(|z.re| - g.X)| ≤ 3*g.d/2)
    (hy : -(3*g.d/2) ≤ z.im) : z ∈ g.keep i := by
  obtain ⟨j,hj⟩ := axis_choice z.re
  exact ⟨h,j,hy,by rwa [offset,hj]⟩

end UniqueCFT.Geometry.Crown.Layout
end
