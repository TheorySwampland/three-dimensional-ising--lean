module

public import UniqueCFT.Geometry.Pulse.TailContact

/-! A local opening in a tilted planar patch of the old tube.
Every changed point of the new rail has its entire closed shadow in
the closure of the opening. This gives separation from the new edge
without choosing a second global graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {a L : ℝ} {i j : Rails a L}

/-- Geometric data for raising the first rail over a single plateau. -/
structure NotchPatch (i j : Rails a L) where
  frame : Point ≃ₜ Point
  space : ∀ p q, spacelike (frame p) (frame q) ↔ spacelike p q
  window : Set ℂ
  opening : Set ℂ
  window_open : IsOpen window
  opening_open : IsOpen opening
  hole_exists : opening.Nonempty
  core_exists : (window \ closure opening).Nonempty
  inside : opening ⊆ window
  shoulder : ∀ z ∈ closure opening, 0 < (frame (plane z)).1 → z ∈ window
  fits : frame '' develop window ⊆ i.capped
  fixed : i.k = j.k
  changed : ∀ x, j.g x ≠ i.g x → (0,x,j.g x) ∈ frame '' develop (closure opening)
  strict : ∀ x, j.g x ≠ i.g x → ∀ z, 0 < (frame (plane z)).1 →
    ¬ spacelike (frame (plane z)) (0,x,j.g x) → z ∈ opening
  slice : Slice
  seams : i.seams ⊆ slice.graph
  tails : plane '' tailWindow a L ⊆ slice.graph
  tilted : frame '' (plane '' opening) ⊆ slice.graph

namespace NotchPatch

variable (d : NotchPatch i j) {p q : Point}

def patch : Set Point := d.frame '' develop d.window
def hole : Set Point := d.frame '' develop d.opening
def core : Set Point := d.frame '' develop (d.window \ closure d.opening)
def outside : Set Point := d.frame '' develop (closure d.opening)ᶜ
def rest : Set Point := j.capped ∩ d.outside

theorem patch_open : IsOpen d.patch := d.frame.isOpenMap _ (isOpen_develop d.window_open)
theorem hole_open : IsOpen d.hole := d.frame.isOpenMap _ (isOpen_develop d.opening_open)
theorem core_open : IsOpen d.core :=
  d.frame.isOpenMap _ (isOpen_develop (d.window_open.sdiff isClosed_closure))
theorem outside_open : IsOpen d.outside :=
  d.frame.isOpenMap _ (isOpen_develop isClosed_closure.isOpen_compl)
theorem rest_open : IsOpen d.rest := j.open_capped.inter d.outside_open

theorem hole_nonempty : d.hole.Nonempty := by
  obtain ⟨z,hz⟩ := d.hole_exists
  exact ⟨_,mem_image_of_mem _ (show z ∈ plane ⁻¹' develop d.opening by rwa [plane_develop])⟩

theorem core_nonempty : d.core.Nonempty := by
  obtain ⟨z,hz⟩ := d.core_exists
  exact ⟨_,mem_image_of_mem _
    (show z ∈ plane ⁻¹' develop (d.window \ closure d.opening) by rwa [plane_develop])⟩

theorem hole_patch : d.hole ⊆ d.patch := image_mono (develop_mono d.inside)
theorem hole_le : d.hole ⊆ i.capped := d.hole_patch.trans d.fits
theorem rest_le : d.rest ⊆ j.capped := inter_subset_left

theorem separate (hp : p ∈ d.hole) (hq : q ∈ d.rest) : spacelike p q := by
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨q,hq₀,rfl⟩ := hq.2
  exact (d.space p q).mpr (spacelike_develop (disjoint_compl_right.mono_left subset_closure) hp hq₀)

theorem retained (hp : p ∈ region i.g) (ho : p ∈ d.outside) : p ∈ region j.g := by
  refine mem_region_of_spacelike j.g_cont j.g_out (pos_of_mem hp) fun x => ?_
  by_cases he : j.g x = i.g x
  · rw [he]
    exact Rails.spacelike_upper (s := i) hp x
  obtain ⟨u,hu,hu'⟩ := d.changed x he
  obtain ⟨v,hv,rfl⟩ := ho
  rw [← hu']
  exact (d.space v u).mpr (spacelike_develop disjoint_compl_left hv hu)

theorem mem_rest (hp : p ∈ i.capped) (ho : p ∈ d.outside) : p ∈ d.rest := by
  have ht : shiftRail a p ∈ opposite i.k := hp.1.2
  rw [d.fixed] at ht
  exact ⟨⟨⟨d.retained hp.1.1 ho,ht⟩,hp.2⟩,ho⟩

theorem core_le : d.core ⊆ d.rest := by
  intro p hp
  exact d.mem_rest (d.fits (image_mono (develop_mono sdiff_subset) hp))
    (image_mono (develop_mono (show d.window \ closure d.opening ⊆ (closure d.opening)ᶜ from fun _ hy => hy.2)) hp)

theorem graph_outside_or_plane (hp : p ∈ d.slice.graph) :
    p ∈ d.outside ∨ ∃ z ∈ closure d.opening, p = d.frame (plane z) := by
  have hc : d.frame '' (plane '' closure d.opening) ⊆ d.slice.graph := by
    refine image_subset_iff.mpr (image_subset_iff.mpr (closure_minimal ?_ ?_))
    · exact image_subset_iff.mp (image_subset_iff.mp d.tilted)
    · exact (d.slice.closed_graph.preimage d.frame.continuous).preimage continuous_plane
  apply or_iff_not_imp_right.mpr
  intro hn
  refine ⟨d.frame.symm p,?_,d.frame.apply_symm_apply p⟩
  intro z hz he
  have hv := hc (mem_image_of_mem _ (mem_image_of_mem _ he))
  have h : p = d.frame (plane z) := by
    by_contra h'
    apply mem_shadow.mp hz
    rw [← d.space,d.frame.apply_symm_apply]
    exact d.slice.separate hp hv h'
  exact hn ⟨z,he,h⟩

theorem graph_outside_or_patch (hp : p ∈ d.slice.graph) (hu : 0 < p.1) :
    p ∈ d.outside ∨ p ∈ d.patch := by
  rcases d.graph_outside_or_plane hp with ho | ⟨z,he,h⟩
  · exact Or.inl ho
  rw [h] at hu
  exact Or.inr ⟨plane z,(show z ∈ plane ⁻¹' develop d.window by
    rw [plane_develop]; exact d.shoulder z he hu),h.symm⟩

theorem graph_contact (hp : p ∈ i.capped) (hq : q ∈ d.slice.graph) (hn : ¬spacelike p q) :
    q ∈ d.rest ∨ q ∈ d.patch := by
  have hb : q.1 ∈ Ioo 0 a := ⟨Rails.above_of_causal d.seams hq hp.1.1 hn,
    Rails.below_of_causal d.seams hq hp.1.2 hn⟩
  have he := Rails.graph_channel d.seams hq hb
  have ht : q ∈ i.capped := by
    rcases Rails.graph_capped_or_plane d.tails hq he with h | ⟨z,hz,rfl⟩
    · exact h
    have hs := hp.2
    change p ∈ interior {u | ∀ v ∈ develop (tailWindow a L), spacelike u v} at hs
    rw [← develop_exterior] at hs
    exact (hs (mem_shadow.mpr hn) hz).elim
  exact (d.graph_outside_or_patch hq hb.1).imp_left (d.mem_rest ht)

theorem upper_contact (hp : p ∈ j.upper) (hq : q ∈ d.slice.graph)
    (hn : ¬spacelike p q) :
    q ∈ i.upper ∨ q ∈ d.hole ∨ ∃ x, j.g x ≠ i.g x ∧ q = (0,x,i.g x) := by
  rcases lt_trichotomy q.1 0 with hu | hu | hu
  · exact .inl (Rails.graph_upper d.seams hq hu)
  · have he := Rails.graph_at_upper d.seams hq hu
    refine .inr (.inr ⟨q.2.1,?_,he⟩)
    intro hx
    rw [← hx] at he
    obtain ⟨x,h⟩ : ∃ x, q = (0,x,j.g x) := ⟨_,he⟩
    subst q
    have hh : reflect p ∈ region (-j.g) := hp
    have hpos := pos_of_mem hh
    have ht : -j.g x < (reflect p).2.2 + ((reflect p).2.1-x)^2 / (reflect p).1 :=
      lt_cover hh _
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hpos] at ht
    apply hn
    simp only [spacelike,reflect] at ht ⊢
    linarith only [ht]
  have h₀ := Rails.graph_above d.seams hq hu
  have h₁ : q ∉ region j.g := fun h => hn (space_symm (spacelike_opposite h hp))
  rcases d.graph_outside_or_plane hq with ho | ⟨z,_,rfl⟩
  · exact (h₁ (d.retained h₀ ho)).elim
  right
  left
  have hz : z ∈ d.opening := by
    by_contra he
    refine h₁ (mem_region_of_spacelike j.g_cont j.g_out hu (fun x => ?_))
    by_cases hx : j.g x = i.g x
    · rw [hx]
      exact Rails.spacelike_upper (s := i) h₀ x
    exact of_not_not fun h => he (d.strict x hx z hu h)
  exact mem_image_of_mem _ (show z ∈ plane ⁻¹' develop d.opening by rwa [plane_develop])

end NotchPatch
end UniqueCFT.Geometry.Pulse
end
