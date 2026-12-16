module

public import UniqueCFT.Lattice.Planar.Mixed.Clip
public import UniqueCFT.Lattice.Curve.AxialSlide

/-! Mixed inward contraction for a local pair of opposing cones.
Only the exterior quantum side is enlarged outside the axial tube.
The closing seams of the two original open regions are filled first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Narrow Set Metric Filter
open scoped Topology

variable {U W V : Set ℂ} {q e : ℂ} {r R d κ : ℝ}

theorem axial_inset (h : PlanePartition U W V)
    (hu : InwardCone U q R κ e) (hv : InwardCone V q R κ (-e))
    (hq : q ∈ closure U) (hr : 0 < r) (hR : r ≤ R)
    (hd : 0 < d) (hd' : d ≤ r) (hk : d < κ * (r/2)) :
    MixedInset (interior (closure U) ∩ axialTube q e r d)
      (interior (closure V) ∪ (closure (axialTube q e r d))ᶜ) (q+r • e) := by
  let G := axialTube q e r d
  let B := interior (closure U) ∩ G
  let D := interior (closure V) ∪ (closure G)ᶜ
  have hg := h.filled.clip (G := G) axialTube.open_set (axialTube.cover q hu.unit hr.le d)
  have hbd : Disjoint B (closure D) := away_closure hg.left hg.left_right
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with s hs
  let f := MixedInset.shrink (q+r • e) s
  have him (z : ℂ) (hz : z ∈ closure B) : f z ∈ B := by
    have hz' : z ∈ closure U := closure_minimal
      (show B ⊆ closure U from inter_subset_left.trans interior_subset) isClosed_closure hz
    obtain ⟨hy,hm⟩ := axialTube.slide hu hv hq hr hR hd hd' hk hs
      (closure_mono (show B ⊆ G from inter_subset_right) hz)
    exact ⟨hm.elim id (fun h => h.1 hz'),hy⟩
  refine ⟨fun z hz => him z (subset_closure hz),?_,
    disjoint_left.mpr (fun z hz he => disjoint_left.mp hbd (him z hz) he)⟩
  intro z hz
  by_cases he : z ∈ closure G
  · obtain ⟨hy,hm⟩ := axialTube.slide hu hv hq hr hR hd hd' hk hs he
    have hz' : f z ∈ interior (closure V) :=
      Or.resolve_right (show f z ∈ D from hz) (fun h => h (subset_closure hy))
    rcases hm with h₀|h₀
    · exact False.elim (disjoint_left.mp h.filled.left_right h₀ hz')
    exact .inl (h₀.2 (interior_subset hz'))
  exact .inr he

end UniqueCFT.Entropy.Planar.PlanePartition
end
