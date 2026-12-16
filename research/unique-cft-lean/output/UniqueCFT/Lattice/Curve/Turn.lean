module

public import UniqueCFT.Lattice.Curve.Regular
public import UniqueCFT.Lattice.Curve.Reverse
public import UniqueCFT.Lattice.Curve.OuterReading
public import UniqueCFT.Lattice.Curve.Arm

/-! A decomposition may use closed arcs to specify the side of an
interface. Passing to the open interiors leaves every reversed base
unchanged off the finite-length boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Set Bornology MeasureTheory
open scoped Topology

variable {A B U V X : Set ℂ} {allowed : ℝ → Prop}
    {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}

theorem RegularBridge.interiors (h : RegularBridge allowed admit B U V) :
    Disjoint (interior B) (interior U) ∧ Disjoint (interior B) (interior V) ∧
    Disjoint (interior U) (interior V) := by
  induction h with
  | @terminal B U V θ d r hr _ hb hu hv =>
    have hs : 0 ≤ 3*r := (mul_pos (by norm_num) hr).le
    have hw := (Windows.arm r hs hs).frame θ d
    subst B
    exact ⟨hw.base_left.mono interior_subset (interior_subset.trans hu),
      hw.base_right.mono interior_subset (interior_subset.trans hv),
      hw.gap.mono (interior_subset.trans hu) (interior_subset.trans hv)⟩
  | swap _ ih => exact ⟨ih.2.1,ih.1,ih.2.2.symm⟩
  | turn hl hr hg _ _ _ =>
    exact ⟨hl.symm.mono interior_subset interior_subset,
      hr.symm.mono interior_subset interior_subset,hg.mono interior_subset interior_subset⟩
  | @split B U V g k ho hs _ _ _ _ =>
    refine ⟨ho.left.symm.mono interior_subset interior_subset,
      ho.right.symm.mono interior_subset interior_subset,disjoint_left.mpr ?_⟩
    intro z hz hu
    have hi : interior U ∩ interior V ⊆ g.seam := by
      intro y hy
      by_contra h
      exact disjoint_left.mp k.disjoint ((ho.inlet (interior_subset hy.1)).resolve_right h)
        ((ho.outlet (interior_subset hy.2)).resolve_right h)
    have hp := (isOpen_interior.inter isOpen_interior).measure_pos volume
      (show (interior U ∩ interior V).Nonempty from ⟨z,hz,hu⟩)
    exact hp.ne' (measure_mono_null hi hs.volume_zero)

theorem RegularBridge.windows (h : RegularBridge allowed admit B U V)
    (hb : IsBounded B) (hu : IsBounded U) (hv : IsBounded V) :
    Windows (interior B) (interior U) (interior V) :=
  ⟨isOpen_interior,isOpen_interior,isOpen_interior,hb.subset interior_subset,
    hu.subset interior_subset,hv.subset interior_subset,h.interiors.1,h.interiors.2.1,
    h.interiors.2.2⟩

theorem turn_subset :
    (closure (U ∪ B ∪ V))ᶜ ⊆ (closure (interior B ∪ interior U ∪ interior V))ᶜ :=
  compl_subset_compl.mpr (closure_mono (union_subset_union
    (union_subset (interior_subset.trans subset_union_right)
      (interior_subset.trans subset_union_left)) interior_subset))

theorem turn_seam (hb : CurveCover (frontier B)) (hu : CurveCover (frontier U))
    (hv : CurveCover (frontier V)) :
    OffSeam (closure (U ∪ B ∪ V))ᶜ (closure (interior B ∪ interior U ∪ interior V))ᶜ := by
  refine ⟨_,(hu.union hb).union hv,fun z hz => ⟨fun h => turn_subset h,?_⟩⟩
  intro h ht
  rw [closure_union,closure_union] at ht
  rcases ht with (hh|hh)|hh
  · exact hz (.inl (.inl ⟨hh,fun hm => h (subset_closure (.inl (.inr hm)))⟩))
  · exact hz (.inl (.inr ⟨hh,fun hm => h (subset_closure (.inl (.inl hm)))⟩))
  exact hz (.inr ⟨hh,fun hm => h (subset_closure (.inr hm))⟩)

theorem GeneralWindows.smaller (h : GeneralWindows B U V)
    (ho : IsOpen X) (hc : CurveCover (frontier X)) (hi : X ⊆ B) (he : OffSeam X B) :
    GeneralWindows X U V := by
  refine ⟨ho,h.left,h.right,?_,h.left_bound,h.right_bound,h.base_left.mono_left hi,
    h.base_right.mono_left hi,h.gap,hc,h.left_curve,h.right_curve⟩
  rcases h.base_bound with hb|hb
  · exact .inl (hb.subset hi)
  right
  apply (hb.union he.symm.small.bounded).subset
  intro z hz
  exact or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h,hz⟩

end UniqueCFT.Entropy.Sweep.Curve
end
