module

public import UniqueCFT.Entropy.Pulse.NotchFit
public import UniqueCFT.Entropy.Pulse.NotchCompare
public import UniqueCFT.Entropy.Pulse.Short.Frame
public import UniqueCFT.Geometry.Pulse.NotchSide
public import UniqueCFT.Entropy.WordMotion

/-! Lorentz transport of the planar witness, including the line-removal
step on the exterior side of the lifted rail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open UniqueCFT.Geometry Geometry.Pulse Geometry.Wedge PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : Wedge.System H} {Ω : H} {r c : ℝ}

/-- The motion transports every open set including the exterior. -/
structure TiltMotion (N : Net H) (Ω : H) (hr : 0 < r) (c : ℝ) where
  u : Motion H
  fixed : u Ω = Ω
  image : ∀ A, IsOpen A → conjugate u (N.alg A) = N.alg (tilt hr c '' A)

theorem tilt_motion (S : Wedge.System H) (h : S.modular.vacuum = Ω)
    (hb : Short.Boosts Ω S.net) (hr : 0 < r) (c : ℝ) :
    Nonempty (TiltMotion S.net Ω hr c) := by
  obtain ⟨u,hu,hf⟩ := hb r⁻¹ (inv_pos.mpr hr)
  refine ⟨S.weyl.vertical c * u,?_,fun A ho => ?_⟩
  · change S.weyl.vertical c (u Ω) = Ω
    rw [hu,← h,S.vacuum_vertical]
  · have he : boost r⁻¹ = tilt hr 0 := by
      funext p
      simp [boost,tilt_apply,div_eq_mul_inv,mul_comm]
    have hg : IsOpen (boost r⁻¹ '' A) := by
      rw [he]
      exact (tilt hr 0).isOpenMap _ ho
    have ht : (fun x => nullMove 0 0 c (boost r⁻¹ x)) = tilt hr c := by
      funext p
      simp [boost,nullMove,tilt_apply,div_eq_mul_inv,mul_comm]
    rw [conjugate_mul,hf _ ho,S.vertical_image _ _ hg,image_image,ht]

namespace TiltMotion

variable {hr : 0 < r} (v : TiltMotion N Ω hr c)

theorem window {A : Set ℂ} (ha : IsOpen A) :
    conjugate v.u (planeNet N A) = N.alg (tilt hr c '' develop A) := by
  rw [planeNet_open _ ha,v.image _ (isOpen_develop ha)]

theorem cut :
    conjugate v.u (planeNet N (above 0)) = N.cut (Wedge.const c) := by
  rw [v.window (open_above _),Net.cut,region_const,develop_above_plane]
  apply congrArg N.alg
  ext p
  constructor
  · rintro ⟨q,⟨h₁,h₂⟩,rfl⟩
    exact ⟨mul_pos hr h₁,lt_add_of_pos_left _ (div_pos h₂ hr)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨(tilt hr c).symm p,⟨div_pos h₁ hr,mul_pos hr (sub_pos.mpr h₂)⟩,
      Homeomorph.apply_symm_apply _ _⟩

include v in
theorem remove (hh : HorizontalRemoval N) {A : Set ℂ} {U : Set Point}
    (ha : IsOpen A) (hu : IsOpen U) (hs : ∀ z ∈ A, z.im ≠ 0 → tilt hr c (plane z) ∈ U)
    {z : ℂ} (hz : z ∈ A) : tilt hr c (plane z) ∈ N.localRegion (N.alg U) := by
  let V := tilt hr c ⁻¹' U
  have hv : IsOpen V := hu.preimage (tilt hr c).continuous
  have hp := hh.full ha hv hs hz
  obtain ⟨W,ho,hw,he⟩ := hp
  refine ⟨_,(tilt hr c).isOpenMap _ ho,mem_image_of_mem _ hw,?_⟩
  have ht := conjugate_mono v.u he
  rw [v.image _ ho,v.image _ hv] at ht
  exact ht.trans (N.mono (image_preimage_subset _ _))

theorem opposite (D : CutData S) (w : TiltMotion S.net Ω hr c) :
    conjugate w.u (planeNet S.net (above 0)).commutant =
      S.net.alg (Wedge.opposite (Wedge.const c)) := by
  rw [← conjugate_commutant,w.cut]
  exact D.dual continuous_const (Subquadratic.of_bounded (M := |c|) fun _ => le_rfl)

end TiltMotion
end UniqueCFT.Entropy.Pulse.Capped
end
