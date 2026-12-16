module

public import UniqueCFT.Lattice.Curve.CommonTube
public import UniqueCFT.Lattice.Narrow.Separator
public import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! Cutting the shared magnetic record into two separated windows.
The separator is fixed once. At smaller error scales only its outer
neighborhood changes, leaving the band estimate uniform. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Narrow

variable {K U P A Y : Set ℂ}

theorem regular_buffer (hk : IsCompact K) (ho : IsOpen U) (hi : K ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∃ q : Separator K Uᶜ d, closure q.region ⊆ U := by
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open ho hi
  have hd : 0 < δ/4 := by linarith
  have hgap : ∀ x ∈ K, ∀ y ∈ Uᶜ, 4*(δ/4) ≤ dist x y := by
    intro x hx y hy
    by_contra! h
    exact hy (hsub (mem_thickening_iff.mpr ⟨x,hx,by rw [dist_comm]; linarith⟩))
  obtain ⟨q⟩ := exists_separator hk.isBounded hd hgap
  refine ⟨δ/4,hd,q,?_⟩
  intro x hx
  by_contra hn
  have he : x ∈ frontier q.region := ⟨hx,fun hi => q.outside hn (interior_subset hi)⟩
  exact hd.not_ge ((q.buffer _ (.inr hn) _ he).trans_eq (dist_self _))

theorem common_sep (hw : Windows P A Y) (hp : CurveCover (frontier P))
    (_ha : CurveCover (frontier A)) (_hy : CurveCover (frontier Y))
    (hd : Disjoint (closure A) (closure Y)) :
    ∃ Γ : Set ℂ, CurveCover Γ ∧ ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ →
      ∃ L R : Set ℂ, BandCut Γ D δ P (L ∪ R) A Y ∧ IsOpen L ∧ IsOpen R ∧
        CurveCover (frontier L) ∧ CurveCover (frontier R) ∧
        Disjoint (closure (A ∪ L)) (closure (Y ∪ R)) := by
  obtain ⟨D,hD,q,hq⟩ := regular_buffer hw.left_bound.isCompact_closure
    (isClosed_closure (s := Y)).isOpen_compl (disjoint_left.mp hd)
  refine ⟨frontier q.region,q.cover,D,hD,?_⟩
  intro δ hδ
  let B := thickening δ (frontier q.region)
  have hi : closure q.region ⊆ (q.region ∪ B) ∩ (closure Y)ᶜ := by
    intro z hz
    refine ⟨?_,hq hz⟩
    by_cases he : z ∈ q.region
    · exact .inl he
    exact .inr (self_subset_thickening hδ _
      (show z ∈ frontier q.region from ⟨hz,fun hi => he (interior_subset hi)⟩))
  obtain ⟨d,_,s,hs⟩ := regular_buffer q.bounded.isCompact_closure
    ((q.open_region.union isOpen_thickening).inter isClosed_closure.isOpen_compl) hi
  let L := P ∩ q.region
  let R := P \ closure s.region
  have hl : IsOpen L := hw.base.inter q.open_region
  have hr : IsOpen R := hw.base.sdiff isClosed_closure
  have hsub : L ∪ R ⊆ P := union_subset inter_subset_left sdiff_subset
  refine ⟨L,R,⟨hw,⟨(hl.union hr).measurableSet,hw.base_bound.subset hsub⟩,hsub,?_,?_⟩,
    hl,hr,?_,?_,?_⟩
  · rintro z ⟨hz,hz'⟩
    have h : z ∈ closure s.region := by_contra fun hn => hz' (.inr ⟨hz,hn⟩)
    exact (hs h).1.resolve_left fun hn => hz' (.inl ⟨hz,hn⟩)
  · intro x hx
    apply q.buffer
    exact hx.imp (fun ha => subset_closure ha) (fun hy => fun h => h (subset_closure hy))
  · exact (hp.union q.cover).mono ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
  · exact hp.frontier_diff (s.cover.mono frontier_closure_subset)
  · have hA : closure (A ∪ L) ⊆ closure q.region :=
      closure_mono (union_subset (subset_closure.trans q.inside) inter_subset_right)
    have hY : closure (Y ∪ R) ⊆ s.regionᶜ := by
      apply closure_minimal _ s.open_region.isClosed_compl
      rintro z (hz|hz) hs'
      · exact (hs (subset_closure hs')).2 (subset_closure hz)
      · exact hz.2 (subset_closure hs')
    exact disjoint_left.mpr fun _ ha hy => hY hy (s.inside (hA ha))

end UniqueCFT.Entropy.Sweep.Curve
end
