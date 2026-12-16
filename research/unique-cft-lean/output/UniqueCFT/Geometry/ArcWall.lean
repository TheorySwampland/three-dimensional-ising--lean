module

public import UniqueCFT.Geometry.ArcTangent
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Convex

/-! A support disk disjoint from the patched boundary lies entirely
on the side determined by its point of tangency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.CapGraph

open Filter Metric Set
open scoped Topology

variable {g : CapGraph} {z : ℂ}

def wall (g : CapGraph) : Set ℂ :=
  g.edge '' Icc 0 g.b ∪ {z | ‖z‖ = g.T ∧ (z.re ≤ 0 ∨ g.b ≤ z.re ∨ z.im ≤ 0)}

private theorem stable_disk (hn : ‖z‖ ≠ g.T) :
    ∀ᶠ w in 𝓝 z, ‖w‖ < g.T ↔ ‖z‖ < g.T := by
  rcases hn.lt_or_gt with hu | hu
  · exact ((continuous_norm.tendsto z).eventually (gt_mem_nhds hu)).mono
      fun _ hw => iff_of_true hw hu
  exact ((continuous_norm.tendsto z).eventually (lt_mem_nhds hu)).mono
    fun _ hw => iff_of_false (le_of_lt hw).not_gt hu.not_gt

theorem stable_off_wall (h : z ∉ g.wall) :
    ∀ᶠ w in 𝓝 z, w ∈ g.body ↔ z ∈ g.body := by
  rcases lt_or_ge z.re 0 with hu | hu
  · have hn : ‖z‖ ≠ g.T := fun he => h (Or.inr ⟨he, Or.inl hu.le⟩)
    filter_upwards [stable_disk hn, (Complex.continuous_re.tendsto z).eventually (gt_mem_nhds hu)]
      with w hw ht
    rw [g.outside (Or.inl (le_of_lt ht)), g.outside (Or.inl hu.le), hw]
  rcases lt_or_ge g.b z.re with hv | hv
  · have hn : ‖z‖ ≠ g.T := fun he => h (Or.inr ⟨he, Or.inr (Or.inl hv.le)⟩)
    filter_upwards [stable_disk hn, (Complex.continuous_re.tendsto z).eventually (lt_mem_nhds hv)]
      with w hw ht
    rw [g.outside (Or.inr (le_of_lt ht)), g.outside (Or.inr hv.le), hw]
  rcases le_or_gt z.im 0 with hy | hy
  · have hn : ‖z‖ ≠ g.T := fun he => h (Or.inr ⟨he, Or.inr (Or.inr hy)⟩)
    have ht := hy.trans_lt (half_pos g.pos)
    filter_upwards [stable_disk hn, (Complex.continuous_im.tendsto z).eventually (gt_mem_nhds ht)]
      with w hw hy'
    rw [g.low hy', g.low ht, hw]
  have hs : z ∈ g.strip :=
    ⟨by rw [abs_of_nonneg hu]; linarith [g.short, g.pos], hy⟩
  have he : z.im ≠ g.height z.re := fun ht => h
    (Or.inl ⟨z.re, ⟨hu,hv⟩, Complex.ext rfl ht.symm⟩)
  have hg := g.lip.continuous.comp Complex.continuous_re
  rcases he.lt_or_gt with ht | ht
  · filter_upwards [g.open_strip.mem_nhds hs,
      (isOpen_lt Complex.continuous_im hg).mem_nhds ht] with w hw hy'
    rw [g.on_strip hw, g.on_strip hs]
    exact iff_of_true hy' ht
  filter_upwards [g.open_strip.mem_nhds hs,
    (isOpen_lt hg Complex.continuous_im).mem_nhds ht] with w hw hy'
  rw [g.on_strip hw, g.on_strip hs]
  exact iff_of_false (le_of_lt hy').not_gt ht.not_gt

theorem one_side {c : ℂ} {r : ℝ} (h : ∀ z ∈ g.wall, r ≤ dist z c) :
    ball c r ⊆ g.body ∨ ball c r ⊆ g.bodyᶜ := by
  have hu : ball c r ⊆ interior g.body ∪ interior g.bodyᶜ := by
    intro z hz
    have ht := stable_off_wall (show z ∉ g.wall from fun hw => (mem_ball.mp hz).not_ge (h z hw))
    by_cases he : z ∈ g.body
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (ht.mono fun _ ha => ha.mpr he))
    exact Or.inr (mem_interior_iff_mem_nhds.mpr (ht.mono fun _ ha => mt ha.mp he))
  have hd : ball c r ∩ (interior g.body ∩ interior g.bodyᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun _ hw => (interior_subset hw.2.2) (interior_subset hw.2.1)
  exact (isPreconnected_iff_subset_of_disjoint.mp (convex_ball c r).isPreconnected _ _
    isOpen_interior isOpen_interior hu hd).imp (·.trans interior_subset) (·.trans interior_subset)

end UniqueCFT.Geometry.CapGraph
end
