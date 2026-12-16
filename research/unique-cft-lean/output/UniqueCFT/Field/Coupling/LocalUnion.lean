module

public import UniqueCFT.Field.Coupling.Local

/-! A compactly supported smooth test in a disjoint union of open
sets splits exactly into its two restrictions. No completion or
exceptional set is involved in the corresponding equality of records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter Set MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology ContDiff

variable {U V : Set (Point 2)} {f : RealTest}

private theorem test_restrict (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hf : HasCompactSupport ⇑f) (ht : tsupport ⇑f ⊆ U ∪ V) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ U ∧ ⇑g = U.indicator (⇑f) := by
  let g := U.indicator (⇑f)
  have hz (x : Point 2) (hx : x ∉ U) : g =ᶠ[𝓝 x] 0 := by
    by_cases hs : x ∈ tsupport (⇑f)
    · have hxv := (ht hs).resolve_left hx
      filter_upwards [hv.mem_nhds hxv] with y hy
      exact indicator_of_notMem (disjoint_left.mp hd.symm hy) _
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    exact indicator_apply_eq_zero.mpr fun _ => hy
  have hc : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · apply (f.smooth ⊤).contDiffAt.congr_of_eventuallyEq
      filter_upwards [hu.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    exact contDiffAt_const.congr_of_eventuallyEq (hz x hx)
  have hcomp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hf.isCompact
    ((show Function.support g ⊆ Function.support (⇑f) by
      rw [show g = U.indicator (⇑f) from rfl, Set.support_indicator]
      exact inter_subset_right).trans (subset_tsupport _))
  refine ⟨hcomp.toSchwartzMap hc, hcomp, ?_, rfl⟩
  exact fun x hx => by_contra fun h => (notMem_tsupport_iff_eventuallyEq.mpr (hz x h)) hx

theorem localField_union (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) :
    localField (U ∪ V) = localField U ⊔ localField V := by
  refine le_antisymm ?_ (sup_le (localField_mono subset_union_left)
    (localField_mono subset_union_right))
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun ht => ?_
  obtain ⟨g, hg, hgu, he⟩ := test_restrict hu hv hd hf ht
  obtain ⟨k, hk, hkv, he'⟩ := test_restrict hv hu hd.symm hf ((union_comm U V) ▸ ht)
  have ha : f = g + k := by
    ext x
    change f x = g x + k x
    rw [he, he']
    have hi := indicator_union_of_disjoint hd (⇑f)
    rw [indicator_eq_self.mpr ((subset_tsupport _).trans ht)] at hi
    exact congrFun hi x
  have mg : Measurable[localField U ⊔ localField V] (fun ξ : TemperedField => ξ g) :=
    (measurable_eval hg hgu).mono le_sup_left le_rfl
  have mk : Measurable[localField U ⊔ localField V] (fun ξ : TemperedField => ξ k) :=
    (measurable_eval hk hkv).mono le_sup_right le_rfl
  rw [ha]
  simpa only [map_add, Pi.add_def] using (mg.add mk).comap_le

end UniqueCFT.Coupling
end
