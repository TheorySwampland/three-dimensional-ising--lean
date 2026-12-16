module

public import UniqueCFT.Entropy.Pulse.Variation.Window
public import UniqueCFT.Entropy.Pulse.Reserve
import Mathlib.Tactic.Linarith

/-! The top midpoint of a planar hole is a boundary reserve for
each side of the split. It is approached from inside the box and from
the part of the original segment outside the closed box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation.Window

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set Filter PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {w d : ℝ} {g f : Profile} {A A' B : Set Point}

private theorem box_open (w : ℝ) : IsOpen (develop (Short.box w)) :=
  isOpen_develop (open_rectangle _ _ _)

private theorem box_point (hw : 0 < w) {u : ℝ} (hu : 0 < u) (hle : u < w) :
    (u,0,u) ∈ develop (Short.box w) := by
  change (⟨0,u⟩ : ℂ) ∈ plane ⁻¹' develop (Short.box w)
  rw [plane_develop]
  exact ⟨⟨neg_lt_zero.mpr hw,hw⟩,hu,hle⟩

private theorem rest_point (h : Window d g f A A' B) (hw : 0 < w) {u : ℝ}
    (hu : w < u) (hle : u < 128*d) : (u,0,u) ∈ A ∩ Short.outside w := by
  refine ⟨h.inside (box_point ((hw.trans hu).trans hle) (hw.trans hu) hle),?_⟩
  change (⟨0,u⟩ : ℂ) ∈ plane ⁻¹' develop (closure (Short.box w))ᶜ
  rw [plane_develop,box_closed hw]
  exact fun hz => hu.not_ge hz.2.2

private theorem rest_rim (h : Window d g f A A' B) (hw : w ∈ Ioo d (2*d)) :
    (w,0,w) ∈ closure (A ∩ Short.outside w) := by
  have hp := h.small.pos
  have hm : w < 128*d := by linarith only [hw.2,hp]
  have ht : Tendsto (fun u : ℝ => (u,(0:ℝ),u)) (𝓝[>] w) (𝓝 (w,0,w)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk
      (continuous_const.prodMk continuous_id)).continuousAt
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm)] with u hu hm
  exact rest_point h (hp.trans hw.1) hu hm

private theorem hole_rim (hw : 0 < w) : (w,0,w) ∈ closure (develop (Short.box w)) := by
  have ht : Tendsto (fun u : ℝ => (u,(0:ℝ),u)) (𝓝[<] w) (𝓝 (w,0,w)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk
      (continuous_const.prodMk continuous_id)).continuousAt
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hw)] with u hu hp
  exact box_point hw hp hu

private theorem apart_rest (hl : Local N.alg) (ho : IsOpen A) (w : ℝ) :
    Apart (N.alg (develop (Short.box w))) (N.alg (A ∩ Short.outside w)) :=
  hl _ _ (ho.inter (outside_open w)) (box_open w) fun _ hx _ hy =>
    spacelike_develop (disjoint_compl_left.mono_right subset_closure) hx.2 hy

theorem rest_test (h : Window d g f A A' B) (hw : w ∈ Ioo d (2*d)) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (ht : CompactTests N (A ∩ Short.outside w)) :
    (spatialGain Ω).test (N.alg (A ∩ Short.outside w)) := by
  have hp := h.small.pos.trans hw.1
  have hn := box_point hp (half_pos hp) (half_lt_self hp)
  have he := (hc _ (box_open w) ⟨_,hn⟩).mono (apart_rest hl h.initial w)
  refine ht.test_of_rim hl hc (h.initial.inter (outside_open w)) he (rest_rim h hw) ?_
  intro y hy
  have hz : (⟨0,w⟩ : ℂ) ∈ closure (Short.box w) := by
    rw [box_closed hp]
    exact ⟨(abs_zero).trans_le hp.le,hp.le,le_rfl⟩
  exact of_not_not fun hn => hy.2 ((mem_shadow (z := ⟨0,w⟩)).mpr hn) hz

theorem hole_test (h : Window d g f A A' B) (hw : w ∈ Ioo d (2*d)) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (ht : CompactTests N (develop (Short.box w))) :
    (spatialGain Ω).test (N.alg (develop (Short.box w))) := by
  have hp := h.small.pos.trans hw.1
  have hm : w < 128*d := by linarith only [hw.2,h.small.pos]
  obtain ⟨u,hu,hv⟩ := exists_between hm
  have he := (hc _ (h.initial.inter (outside_open w))
    ⟨_,rest_point h hp hu hv⟩).mono (apart_rest hl h.initial w).symm
  refine ht.test_of_rim hl hc (box_open w) he (hole_rim hp) ?_
  intro y hy
  have hz : (⟨0,w⟩ : ℂ) ∉ Short.box w := fun h => (lt_irrefl w h.2.2)
  exact of_not_not fun hn => hz (hy ((mem_shadow (z := ⟨0,w⟩)).mpr hn))

end UniqueCFT.Entropy.Pulse.Variation.Window
end
