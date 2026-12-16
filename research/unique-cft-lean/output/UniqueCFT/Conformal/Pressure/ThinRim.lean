module

public import UniqueCFT.Conformal.Pressure.ThinUnion
public import UniqueCFT.Entropy.Pulse.Short.Screen
public import UniqueCFT.Geometry.Pulse.Anchor

/-! The top edge of a shallow opening is included by closure, also
at the zeros of the roof. The upper development therefore keeps its
entire causal trace on the common graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Set Notch

variable {t w : ℝ} {ht : 0 < t} {f g : Profile} {σ : Slice} {z : ℂ}

def thinRegion (ht : 0 < t) (f : Profile) : Set Point :=
  tilt ht 0 '' develop (Notch.upper (t • f) 0)

theorem thinRegion_open (ht : 0 < t) (hf : Roof f) : IsOpen (thinRegion ht f) :=
  (tilt ht 0).isOpenMap _ (isOpen_develop (upper_open (roof_scale hf ht) _))

theorem thinRegion_wedge (ht : 0 < t) (hf : Roof f) : thinRegion ht f ⊆ region 0 := by
  rw [← tilt_base (ht := ht)]
  exact image_mono (develop_mono (upper_half (roof_scale hf ht)))

structure ThinRim (ht : 0 < t) (w : ℝ) (f : Profile) (σ : Slice) : Prop where
  box : plane '' frontier (Geometry.Pulse.Short.box w) ⊆ σ.graph
  patch : tilt ht 0 '' (plane '' closure (opening (t • f))) ⊆ σ.graph
  base : plane '' {z : ℂ | z.im = 0} ⊆ σ.graph

theorem thin_rim {δ : ℝ} (h : Anchor (-w) w w δ f g) (ht : 0 < t) (ht' : t < 1) :
    ∃ σ, ThinRim ht w (fun x => max (f x) (g x)) σ := by
  obtain ⟨σ,ha,hb,hc⟩ := h.slice ht ht'
  exact ⟨σ,ha,hb,hc⟩

namespace ThinRim

variable (h : ThinRim ht w f σ)

private theorem upper_edge (hf : Roof f) (hz : z ∈ frontier (Notch.upper f 0)) :
    z.im = f z.re := by
  rw [(upper_open hf _).frontier_eq] at hz
  have h₁ : f z.re - 0 ≤ z.im :=
    closure_minimal (s := Notch.upper f 0) (t := {y : ℂ | f y.re - 0 ≤ y.im})
      (fun y h => (show f y.re - 0 < y.im from h).le)
      (isClosed_le ((hf.continuous.comp Complex.continuous_re).sub continuous_const)
        Complex.continuous_im) hz.1
  exact (le_antisymm (le_of_not_gt hz.2) h₁).trans (sub_zero _)

private theorem lip_mem (hz : 0 < z.im) (hy : z.im ≤ f z.re) :
    z ∈ closure (opening f) := by
  let v (a : ℝ) : ℂ := ⟨z.re,a⟩
  have hc : Continuous v := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_id)
  have hi : v '' Ioo 0 (f z.re) ⊆ opening f := by
    rintro _ ⟨a,ha,rfl⟩
    exact ha
  have hv : z.im ∈ closure (Ioo 0 (f z.re)) := by
    rw [closure_Ioo (hz.trans_le hy).ne]
    exact ⟨hz.le,hy⟩
  exact (image_closure_subset_closure_image hc).trans (closure_mono hi)
    (mem_image_of_mem _ hv)

include h

theorem tilted (hz : 0 < z.im) (hy : z.im ≤ (t • f) z.re) :
    tilt ht 0 (plane z) ∈ σ.graph :=
  h.patch (mem_image_of_mem _ (mem_image_of_mem _ (lip_mem hz hy)))

theorem stable (hf : Roof f) : σ.StableOn (thinRegion ht f) := by
  apply Slice.stable_tilt (upper_open (roof_scale hf ht) 0)
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  have he := upper_edge (roof_scale hf ht) hz
  have hn := (roof_scale hf ht).nonneg z.re
  rcases (hn.trans_eq he.symm).eq_or_lt with h₀ | h₀
  · have ht' : tilt ht 0 (plane z) = plane z := by simp [tilt_apply,plane,h₀.symm]
    rw [ht']
    exact h.base (mem_image_of_mem _ h₀.symm)
  · exact h.tilted h₀ he.le

theorem split {q : Point} (hq : q ∈ σ.graph) (hv : q ∈ region 0) :
    q ∈ thinRegion ht f ∨ ∃ z : ℂ, 0 < z.im ∧ z.im ≤ t * f z.re ∧
      q = tilt ht 0 (plane z) := by
  rw [← tilt_base (ht := ht)] at hv
  obtain ⟨y,hy,rfl⟩ := hv
  apply or_iff_not_imp_left.mpr
  intro hn
  have he : ¬shadow y ⊆ Notch.upper (t • f) 0 :=
    fun hu => hn (mem_image_of_mem _ hu)
  obtain ⟨z,hz,hu⟩ := not_subset.mp he
  have hp : 0 < z.im := hy hz
  have hle : z.im ≤ (t • f) z.re := (le_of_not_gt hu).trans_eq (sub_zero _)
  refine ⟨z,hp,hle,of_not_not fun hne => ?_⟩
  exact mem_shadow.mp hz ((tilt_spacelike ht 0 _ _).mp (σ.separate hq (h.tilted hp hle) hne))

end ThinRim
end UniqueCFT.Entropy.Pulse
end
