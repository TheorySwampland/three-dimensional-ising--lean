module

public import UniqueCFT.Geometry.Pulse.CapWindow
public import UniqueCFT.Geometry.Pulse.TailSlice
public import UniqueCFT.Geometry.Pulse.SliceRegion
import Mathlib.Tactic.Linarith

/-! On a strict graph containing the horizontal tails, each point
inside the channel is either in its capped part or on the horizontal
plane. The only uncovered points there are on two ordinary circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

variable {a L : ℝ} {z : ℂ} {s : Rails a L} {f : Slice} {p : Point}

theorem Slice.closed_graph (f : Slice) : IsClosed f.graph :=
  isClosed_eq (f.lip.continuous.comp continuous_position) continuous_time

theorem Slice.closure_plane {U : Set ℂ} (hf : plane '' U ⊆ f.graph) :
    plane '' closure U ⊆ f.graph :=
  image_subset_iff.mpr (closure_minimal (image_subset_iff.mp hf)
    (f.closed_graph.preimage continuous_plane))

theorem Slice.develop_or_plane {U : Set ℂ} (hf : plane '' U ⊆ f.graph) (hp : p ∈ f.graph) :
    p ∈ develop (closure U)ᶜ ∨ p ∈ plane '' closure U := by
  apply or_iff_not_imp_right.mpr
  intro hn y hy hc
  have he : p = plane y := by
    by_contra h
    exact mem_shadow.mp hy (f.separate hp (closure_plane hf (mem_image_of_mem _ hc)) h)
  exact hn ⟨y,hc,he.symm⟩

theorem Rails.graph_capped_or_plane (hf : plane '' tailWindow a L ⊆ f.graph)
    (hp : p ∈ f.graph) (hc : p ∈ s.channel) :
    p ∈ s.capped ∨ p ∈ plane '' closure (tailWindow a L) := by
  refine (Slice.develop_or_plane hf hp).imp_left (fun h => ⟨hc,?_⟩)
  rw [develop_exterior] at h
  exact h

theorem Rails.plane_capped (hc : plane z ∈ s.channel) (hz : z ∈ capWindow a L) :
    plane z ∈ s.capped := by
  have ht : plane z ∈ develop (closure (tailWindow a L))ᶜ := by
    change z ∈ plane ⁻¹' develop (closure (tailWindow a L))ᶜ
    rw [plane_develop]
    rw [capWindow_eq] at hz
    exact hz.2
  rw [develop_exterior] at ht
  exact ⟨hc,ht⟩

theorem mem_cap_sphere (hz : z ∈ band a) {e : ℝ}
    (he : (z.re - e)^2 = (capWidth a z.im)^2) :
    z ∈ sphere (⟨e,a/2⟩ : ℂ) (a/2) := by
  have ha : 0 < a := lt_trans hz.1 hz.2
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (half_pos ha).le,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im]
  rw [← sq,he,capWidth,Real.sq_sqrt (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le))]
  ring

theorem cap_or_tail (hz : z ∈ band a)
    (hl : z ∉ sphere (⟨0,a/2⟩ : ℂ) (a/2)) (hr : z ∉ sphere (⟨L,a/2⟩ : ℂ) (a/2)) :
    z ∈ capWindow a L ∨ z ∈ tailWindow a L := by
  apply or_iff_not_imp_right.mpr
  intro hn
  refine ⟨hz.1,hz.2,?_,?_⟩
  · have h := le_of_not_gt (fun h => hn ⟨hz.1,hz.2,.inl h⟩)
    exact lt_of_le_of_ne h fun he => hl (mem_cap_sphere hz (by rw [sub_zero,← he,neg_sq]))
  · have h := le_of_not_gt (fun h => hn ⟨hz.1,hz.2,.inr h⟩)
    exact lt_of_le_of_ne h fun he => hr (mem_cap_sphere hz (by rw [he,add_sub_cancel_left]))

end UniqueCFT.Geometry.Pulse
end
