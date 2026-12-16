module

public import UniqueCFT.Lattice.Planar.Mixed.Clip
public import UniqueCFT.Lattice.Curve.AxialSlide

/-! Inward homotheties along a straight classical boundary.
The quantum regions are strictly separated under the contraction,
while the line along the classical edge stays fixed as a set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Narrow Set Metric Filter
open scoped Topology

variable {U W V : Set ℂ} {q e z : ℂ} {r l d κ : ℝ}

private theorem remove_record (hu : z ∈ interior (closure (U ∪ W))) (hw : z ∉ closure W) :
    z ∈ interior (closure U) := by
  have hi : interior (closure (U ∪ W)) ∩ (closure W)ᶜ ⊆ closure U := by
    intro y hy
    have hh := interior_subset hy.1
    rw [closure_union] at hh
    exact hh.resolve_right hy.2
  exact interior_maximal hi (isOpen_interior.inter isClosed_closure.isOpen_compl) ⟨hu,hw⟩

theorem relative_inset (h : PlanePartition U W V)
    (hu : RelativeCone U W q l κ e) (hv : RelativeCone V W q l κ (-e))
    (hw : StraightBoundary W q e l)
    (hq : q ∈ closure U) (hr : 0 < r) (hl : r ≤ l)
    (hd : 0 < d) (hd' : d ≤ r) (hk : d < κ * (r/2)) :
    MixedInset (interior (closure U) ∩ axialTube q e r d)
      (interior (closure V) ∪ (closure (axialTube q e r d))ᶜ) (q+r • e) := by
  let G := axialTube q e r d
  let B := interior (closure U) ∩ G
  let D := interior (closure V) ∪ (closure G)ᶜ
  let A := interior (closure (U ∪ W))
  have hav : Disjoint A (interior (closure V)) :=
    fill_disjoint isOpen_interior (fill_disjoint h.right
      (disjoint_union_right.mpr ⟨h.left_right.symm,h.center_right.symm⟩)).symm
  have hbd : Disjoint (A ∩ G) (closure D) := by
    apply away_closure (isOpen_interior.inter axialTube.open_set)
    exact disjoint_union_right.mpr ⟨hav.mono_left inter_subset_left,
      disjoint_left.mpr fun _ hz he => he (subset_closure hz.2)⟩
  have hh : closure G ⊆ ball q (4*l) :=
    (closure_mono (axialTube.subset hu.unit)).trans (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with s hs
  let f := MixedInset.shrink (q+r • e) s
  have hc {z} (hz : z ∈ closure G) : f z ∈ closure W ↔ z ∈ closure W :=
    hw z (hh hz) r ⟨hr.le,hl⟩ s hs
  have him (z : ℂ) (hz : z ∈ closure B) : f z ∈ A ∩ G := by
    have hz' : z ∈ closure U := closure_minimal
      (show B ⊆ closure U from inter_subset_left.trans interior_subset) isClosed_closure hz
    obtain ⟨hy,hm⟩ := axialTube.slide_relative hu hv hq hr hl hd hd' hk hs
      (closure_mono (show B ⊆ G from inter_subset_right) hz)
    exact ⟨hm.elim id (fun h => h.1 hz'),hy⟩
  refine ⟨?_,?_,disjoint_left.mpr (fun z hz he => disjoint_left.mp hbd (him z hz) he)⟩
  · intro z hz
    have h₁ := him z (subset_closure hz)
    have h₂ : z ∉ closure W := disjoint_left.mp
      (away_closure isOpen_interior h.filled.left_center) hz.1
    exact ⟨remove_record h₁.1 (mt (hc (subset_closure hz.2)).mp h₂),h₁.2⟩
  intro z hz
  by_cases he : z ∈ closure G
  · obtain ⟨hy,hm⟩ := axialTube.slide_relative hu hv hq hr hl hd hd' hk hs he
    have hz' : f z ∈ interior (closure V) :=
      Or.resolve_right (show f z ∈ D from hz) (fun h => h (subset_closure hy))
    rcases hm with h₀|h₀
    · exact False.elim (disjoint_left.mp hav h₀ hz')
    have h₂ : f z ∉ closure W := disjoint_left.mp
      (away_closure isOpen_interior h.filled.center_right.symm) hz'
    exact .inl (remove_record (h₀.2 (interior_subset hz')) (mt (hc he).mpr h₂))
  exact .inr he

end UniqueCFT.Entropy.Planar.PlanePartition
end
