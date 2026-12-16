module

public import UniqueCFT.Geometry.Pulse.AnchorShadow
public import UniqueCFT.Geometry.Pulse.FlatChannel
public import UniqueCFT.Geometry.Wedge.Covariance

/-! Splitting a spacelike section at the rim of a fixed window. On a
second inertial chart one may first localize to the planar points of
the opening, then pass to its whole development. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {U V : Set ℂ} {σ : Slice} {q : Point} {t c : ℝ}

theorem Slice.split_rim (ho : IsOpen U) (hb : plane '' frontier U ⊆ σ.graph)
    (hq : q ∈ σ.graph) :
    q ∈ develop U ∨ q ∈ develop (closure U)ᶜ ∨ q ∈ plane '' frontier U := by
  by_cases he : q ∈ plane '' frontier U
  · exact .inr (.inr he)
  have hf : closure U ∩ shadow q ⊆ U := by
    rintro z ⟨hz,hs⟩
    by_contra hu
    have h : plane z ∈ plane '' frontier U := by
      rw [ho.frontier_eq]
      exact mem_image_of_mem _ ⟨hz,hu⟩
    exact mem_shadow.mp hs (σ.separate hq (hb h) fun e => he (e.symm ▸ h))
  by_cases hi : (shadow q ∩ U).Nonempty
  · have h : IsPreconnected (shadow q) := (convex_closedBall _ _).isPreconnected
    exact .inl (h.subset_of_closure_inter_subset ho hi hf)
  exact .inr (.inl fun z hz hm => hi ⟨z,hz,hf ⟨hm,hz⟩⟩)

theorem Slice.stable_base (hb : plane '' {z : ℂ | z.im = 0} ⊆ σ.graph) :
    σ.StableOn (region 0) := by
  have ht : develop (above 0) = region 0 := (develop_above_plane 0).trans (region_const 0).symm
  rw [← ht]
  have ho : IsOpen (above 0) := isOpen_lt continuous_const Complex.continuous_im
  apply Slice.stable_develop ho
  refine (image_mono ?_).trans hb
  rw [ho.frontier_eq]
  rintro z ⟨hz,hn⟩
  have hh : 0 ≤ z.im := closure_minimal (s := above 0) (t := {y : ℂ | 0 ≤ y.im})
    (fun y h => (show 0 < y.im from h).le)
    (isClosed_le continuous_const Complex.continuous_im) hz
  exact le_antisymm (le_of_not_gt hn) hh

theorem tilt_base {ht : 0 < t} : tilt ht 0 '' develop (above 0) = region 0 := by
  rw [develop_above_plane,show (0 : Profile) = Wedge.const 0 from rfl,region_const]
  ext p
  constructor
  · rintro ⟨q,⟨h₁,h₂⟩,rfl⟩
    exact ⟨mul_pos ht h₁,by simpa only [tilt_apply,add_zero] using div_pos h₂ ht⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨(tilt ht 0).symm p,⟨div_pos h₁ ht,?_⟩,Homeomorph.apply_symm_apply _ _⟩
    exact mul_pos ht (sub_pos.mpr h₂)

theorem tilt_outside {ht : 0 < t}
    (hh : ∀ z ∈ U, tilt ht c (plane z) ∈ develop (closure V)ᶜ) :
    tilt ht c '' develop U ⊆ develop (closure V)ᶜ := by
  rintro _ ⟨p,hp,rfl⟩ z hz ha
  apply mem_shadow.mp hz
  have h := spacelike_of_shadow (q := (tilt ht c).symm (plane z)) hp (by
    intro y hy
    rw [← tilt_spacelike ht c,Homeomorph.apply_symm_apply]
    exact of_not_not fun h => hh y hy (mem_shadow.mpr h) ha)
  rwa [← tilt_spacelike ht c,Homeomorph.apply_symm_apply] at h

end UniqueCFT.Geometry.Pulse
end
