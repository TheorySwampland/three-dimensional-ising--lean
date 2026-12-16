module

public import UniqueCFT.Conformal.Pressure.ThinRim

/-! Rejoin the outside part of the upper development with its own
opening, leaving the inner opening out. At the inclined roof the seam
theorem is used only on a patch disjoint from the fixed box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set Notch PulseWord.Algebra
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Net H} {w δ t : ℝ} {ht : 0 < t} {f g : Profile} {z : ℂ}
    {σ : Slice}

def thinRest (ht : 0 < t) (w : ℝ) (f : Profile) :=
  thinRegion ht f ∩ Geometry.Pulse.Short.outside w

theorem thinRest_open (ht : 0 < t) (w : ℝ) (hf : Roof f) : IsOpen (thinRest ht w f) :=
  (thinRegion_open ht hf).inter (outside_open w)

theorem thinRest_le (hf : Roof f) (ht : 0 < t) (w : ℝ) :
    thinRest ht w f ⊆ leftover w 0 :=
  inter_subset_inter (thinRegion_wedge ht hf) Subset.rfl

theorem ThinRim.rest (h : ThinRim ht w f σ) (hf : Roof f) :
    σ.StableOn (thinRest ht w f) :=
  (h.stable hf).inter (Slice.stable_outside h.box)

theorem ThinRim.leftover (h : ThinRim ht w f σ) :
    σ.StableOn (leftover w 0) :=
  (Slice.stable_base h.base).inter (Slice.stable_outside h.box)

private theorem outside_height (a : Anchor (-w) w w δ f g) (ht' : t < 1)
    (hz : 0 < z.im) (hu : tilt ht 0 (plane z) ∈ Geometry.Pulse.Short.outside w)
    (hy : z.im < t * max (f z.re) (g z.re)) : z.im < t * g z.re := by
  rw [mul_max_of_nonneg _ _ ht.le] at hy
  rcases lt_max_iff.mp hy with h | h
  · have hv := a.inside ht ht' hz h.le
    exact (hu (foot_mem _) (subset_closure (hv (foot_mem _)))).elim
  · exact h

theorem thinOpening_outside (a : Anchor (-w) w w δ f g) (ht : 0 < t) (ht' : t < 1) :
    thinOpening N ht g ≤ N.alg (leftover w 0) := by
  apply N.mono
  apply subset_inter
  · rw [← tilt_base (ht := ht)]
    exact image_mono (develop_mono inter_subset_left)
  · exact tilt_outside fun z hz => a.outside ht ht' hz.1 (show z.im < t*g z.re from hz.2).le

namespace ThinPlane

variable (p : ThinPlane G)

include p

private theorem outside_patch (K : Kinematics G) (a : Anchor (-w) w w δ f g)
    (ht' : t < 1) (hf : Roof f) (hg : Roof g) (hz : 0 < z.im)
    (hu : tilt ht 0 (plane z) ∈ Geometry.Pulse.Short.outside w) :
    tilt ht 0 (plane z) ∈ G.net.localRegion
      (join (G.net.alg (thinRest ht w (fun x => max (f x) (g x)))) (thinOpening G.net ht g)) := by
  let U := above 0 ∩ plane ⁻¹' (tilt ht 0 ⁻¹' Geometry.Pulse.Short.outside w)
  let k := fun x => max (f x) (g x)
  let A := U ∩ Notch.upper (t • k) 0
  have hU : IsOpen U := (open_above _).inter
    (((outside_open w).preimage (tilt ht 0).continuous).preimage continuous_plane)
  have hA : IsOpen A := hU.inter (upper_open (roof_scale (hf.join hg) ht) 0)
  have hb := opening_open (roof_scale hg ht)
  have he : planeNet G.net U ≤ join (planeNet G.net A) (planeNet G.net (opening (t • g))) := by
    apply p.seam (roof_scale (hf.join hg) ht) hU hA hb
    intro y hy hn
    rcases hn.lt_or_gt with h | h
    · exact .inr ⟨hy.1,outside_height a ht' hy.1 hy.2 h⟩
    · exact .inl ⟨hy,by simpa only [Notch.upper,mem_ofPred_eq,sub_zero] using h⟩
  have hd : tilt ht 0 '' develop A ⊆ thinRest ht w k :=
    subset_inter (image_mono (develop_mono inter_subset_right))
      (tilt_outside (fun _ hy => hy.1.2))
  have hh := conjugate_mono (ThinFrame.motion K 0 t) he
  rw [conjugate_join,thin_chart K ht hU,thin_chart K ht hA,thin_chart K ht hb] at hh
  refine ⟨_,(tilt ht 0).isOpenMap _ (isOpen_develop hU),?_,
    hh.trans (join_mono (G.net.mono hd) le_rfl)⟩
  exact mem_image_of_mem _ (show z ∈ plane ⁻¹' develop U by
    rw [plane_develop]; exact ⟨hz,hu⟩)

theorem rejoin_outside (K : Kinematics G) (hp : Propagates G.net)
    (a : Anchor (-w) w w δ f g) (ht' : t < 1)
    (hf : Roof f) (hg : Roof g) (h : ThinRim ht w (fun x => max (f x) (g x)) σ) :
    join (G.net.alg (thinRest ht w (fun x => max (f x) (g x)))) (thinOpening G.net ht g) =
      G.net.alg (leftover w 0) := by
  refine le_antisymm (join_le.mpr ⟨G.net.mono (thinRest_le (hf := hf.join hg) ht w),
      thinOpening_outside a ht ht'⟩)
    ((hp σ _ _ (leftover_open w 0) (G.net.isOpen_localRegion _) ?_).trans (G.net.localRegion_le _))
  intro x hx y hy hn
  have hv := h.leftover x hx y hy hn
  rcases h.split hy hv.1 with hr | ⟨z,hz,_,rfl⟩
  · exact ⟨_,thinRest_open ht w (hf.join hg),⟨hr,hv.2⟩,le_join_left _ _⟩
  · exact p.outside_patch K a ht' hf hg hz hv.2

end ThinPlane
end UniqueCFT.Entropy.Pulse
end
