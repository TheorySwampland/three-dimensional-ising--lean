module

public import UniqueCFT.Geometry.Pulse.SliceRegion
import Mathlib.Tactic.Linarith

/-!
# Flat parts of each seam

At a point of the seam outside the compact interval of deformation,
all nearby points of the horizontal plane off the seam lie on the
appropriate side. Compactness is used only on the interval of change.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {a L b c x : ℝ} {s : Rails a L} {g : ℝ → ℝ}

/-- Simultaneous neighborhoods for both signs of the normal displacement. -/
theorem flat_section (hc : Continuous g) (hs : ∀ y, y ∉ Ioo 0 L → g y = a)
    (hf : ∀ y, y ∉ Icc b c → g y = a) (hx : x ∉ Icc b c) :
    ∃ A : Set ℂ, IsOpen A ∧ (⟨x,a⟩ : ℂ) ∈ A ∧
      ∀ z ∈ A, (a < z.im → shiftRail a (plane z) ∈ region g) ∧
        (z.im < a → shiftRail a (plane z) ∈ opposite g) := by
  have h₁ : IsOpen {p : Point | ∀ y ∈ Icc b c, spacelike p (0,y,g y)} :=
    isOpen_spacelike_family isCompact_Icc (by fun_prop)
  refine ⟨_, h₁.preimage ((continuous_shiftRail a).comp continuous_plane), ?_, ?_⟩
  · intro y hy
    simp only [Function.comp_apply, shiftRail, plane, spacelike, sub_self, zero_mul,
      zero_add]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun he => hx (he.symm ▸ hy))
  intro z hz
  have h : z.im ≠ a → ∀ y, spacelike (shiftRail a (plane z)) (0,y,g y) := by
    intro hn y
    by_cases hy : y ∈ Icc b c
    · exact hz y hy
    rw [hf y hy]
    simp only [shiftRail, plane, spacelike, sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr hn)) (sq_nonneg _)
  exact ⟨fun hy => mem_region_of_spacelike hc hs (sub_pos.mpr hy) (h hy.ne'),
    fun hy => mem_opposite_of_spacelike hc hs (sub_neg.mpr hy) (h hy.ne)⟩

namespace Rails

theorem flat_upper (h : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.g y = 0)
    (hx : x ∉ Icc b c) :
    ∃ A : Set ℂ, IsOpen A ∧ (⟨x,0⟩ : ℂ) ∈ A ∧
      ∀ z ∈ A, z.im ≠ 0 → plane z ∈ s.channel ∪ s.upper := by
  obtain ⟨A,ho,hp,ht⟩ := flat_section s.g_cont s.g_out hf hx
  obtain ⟨f,hf'⟩ := h.exists_slice
  have hu : plane ⟨x,0⟩ ∈ s.lowerInterior := by
    have he : (0,x,s.g x) ∈ f.graph := hf' (Or.inl ⟨x,rfl⟩)
    rw [hf x hx] at he
    exact graph_below hf' he s.pos
  have hl : IsOpen s.lowerInterior :=
    (isOpen_opposite _).preimage (continuous_shiftRail _)
  refine ⟨_, ho.inter (hl.preimage continuous_plane), ⟨hp,hu⟩, ?_⟩
  rintro z ⟨hz,hq⟩ hn
  rcases hn.lt_or_gt with hh | hh
  · exact Or.inr (by simpa only [shiftRail,sub_zero,upper] using (ht z hz).2 hh)
  exact Or.inl ⟨by simpa only [shiftRail,sub_zero] using (ht z hz).1 hh,hq⟩

theorem flat_lower (h : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.k y = a)
    (hx : x ∉ Icc b c) :
    ∃ A : Set ℂ, IsOpen A ∧ (⟨x,a⟩ : ℂ) ∈ A ∧
      ∀ z ∈ A, z.im ≠ a → plane z ∈ s.channel ∪ s.lower := by
  obtain ⟨A,ho,hp,ht⟩ := flat_section s.k_cont s.k_out hf hx
  obtain ⟨f,hf'⟩ := h.exists_slice
  have hu : plane ⟨x,a⟩ ∈ region s.g := by
    have he : (a,x,s.k x) ∈ f.graph := hf' (Or.inr ⟨x,rfl⟩)
    rw [hf x hx] at he
    exact graph_above hf' he s.pos
  refine ⟨_, ho.inter ((isOpen_region _).preimage continuous_plane), ⟨hp,hu⟩, ?_⟩
  rintro z ⟨hz,hq⟩ hn
  rcases hn.lt_or_gt with hh | hh
  · exact Or.inl ⟨hq,(ht z hz).2 hh⟩
  exact Or.inr ((ht z hz).1 hh)

end Rails
end UniqueCFT.Geometry.Pulse
end
