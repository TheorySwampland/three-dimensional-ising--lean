module

public import UniqueCFT.Lattice.Planar.SeamGrid
public import UniqueCFT.Lattice.Planar.SeamLimit
public import UniqueCFT.Lattice.GermJoin.Window

/-! The actual exterior intersection on the plane. First let the gaps
in a fixed finite grid shrink, then shrink the excluded neighborhood
of the original seam. All such passages take place inside a bounded
reference window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open QFTModel.Ising3D MeasureTheory Filter Set Coupling Narrow Narrow.Germ Metric

variable {μ : FieldLaw} (D : Records μ) (hs : D.system.Split) (hgen : LocallyGenerated μ)
    {i : Patch} {f : TemperedField → ℝ} {S : Set Patch} {r : ℝ} {c : ℂ}

include hs hgen

theorem project_compact_of_cut {K Γ : Set ℂ}
    (hfine : D.system.Fine (i.core \ Γ) S)
    (hK : IsCompact K) (hi : K ⊆ i.core \ Γ)
    (hf : MemLp f 2 μ.toMeasure)
    (hx : ∀ j : ↥(D.system.cuts i S), AEStronglyMeasurable[localGerm j.val.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm (i.window \ K)]
      (μ.toMeasure[f * D.q i | localGerm i.window]) μ.toMeasure := by
  obtain ⟨l, hl, hcut⟩ := D.fine_grid_of_cut hfine hK hi
  let A := patches (cells hK.isBounded hl) l 0
  have hA : CurveCover (frontier A) := patches_frontier _ (half_pos hl)
  have hc := seams_compact hK.isBounded hl
  have he := germ_of_thickening ((i.bounded.subset (show i.window \ A ⊆ i.window from sdiff_subset)).union hc.isBounded)
    (D.project_grid_gap hs hK hl hcut (hf.integrable (by norm_num)) hx)
  have hq := (D.correction i).record.mono (localGerm_le _)
  have hmem := (hq.mul_memLp hf).condExp (m := localGerm i.window) (by norm_num)
  have hr := germ_of_lp_le hmem he (hgen.union_curve_le
    (i.window_cover.frontier_diff hA) hc.isClosed (seams_cover hK.isBounded hl))
  exact hr.mono (localGerm_mono
    (sdiff_subset_sdiff Subset.rfl (patches_cover hK.isBounded hl)))

theorem project_compact {K : Set ℂ}
    (hfine : D.system.Fine (i.core \ sphere c r) S)
    (hK : IsCompact K) (hi : K ⊆ i.core \ sphere c r)
    (hf : MemLp f 2 μ.toMeasure)
    (hx : ∀ j : ↥(D.system.cuts i S), AEStronglyMeasurable[localGerm j.val.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm (i.window \ K)]
      (μ.toMeasure[f * D.q i | localGerm i.window]) μ.toMeasure :=
  D.project_compact_of_cut hs hgen hfine hK hi hf hx

theorem project_ring_of_cut {Λ : Set ℂ} (hΛ : IsCompact Λ) (hcov : CurveCover Λ)
    (hfine : D.system.Fine (i.core \ Λ) S)
    (hf : MemLp f 2 μ.toMeasure)
    (hx : ∀ j : ↥(D.system.cuts i S), AEStronglyMeasurable[localGerm j.val.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm i.ring]
      (μ.toMeasure[f * D.q i | localGerm i.window]) μ.toMeasure := by
  let Γ := frontier i.core ∪ Λ
  have hΓ : IsClosed Γ := isClosed_frontier.union hΛ.isClosed
  have hb : Bornology.IsBounded Γ :=
    (i.compact_core.isBounded.subset frontier_subset_closure).union hΛ.isBounded
  have hq := (D.correction i).record.mono (localGerm_le _)
  refine germ_of_lp_le ((hq.mul_memLp hf).condExp (by norm_num)) ?_
    (hgen.union_curve_le (i.window_cover.frontier_diff i.core_cover) hΓ
      (i.core_cover.union hcov))
  apply germ_of_thickening ((i.bounded.subset i.ring_inside).union hb)
  intro δ hδ
  let K := closure i.core \ thickening δ Γ
  have hK : IsCompact K := i.compact_core.diff isOpen_thickening
  have hsub : K ⊆ i.core \ Λ := by
    intro x hx
    have h := inside_of_away (U := i.core) (Γ := Λ) hδ hx
    exact ⟨interior_subset h.1, h.2⟩
  apply (D.project_compact_of_cut hs hgen hfine hK hsub hf hx).mono
  apply localGerm_mono
  intro x hw
  by_cases hu : x ∈ i.core
  · exact thickening_subset_of_subset _ subset_union_right
      (by_contra fun hn => hw.2 ⟨subset_closure hu, hn⟩)
  · exact self_subset_thickening hδ _ (Or.inl ⟨hw.1, hu⟩)

theorem project_ring (hfine : D.system.Fine (i.core \ sphere c r) S)
    (hf : MemLp f 2 μ.toMeasure)
    (hx : ∀ j : ↥(D.system.cuts i S), AEStronglyMeasurable[localGerm j.val.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm i.ring]
      (μ.toMeasure[f * D.q i | localGerm i.window]) μ.toMeasure :=
  D.project_ring_of_cut hs hgen (isCompact_sphere c r) (CurveCover.sphere c r) hfine hf hx

/-- Each small core is allowed to be ignored in a separate version of
the same L² vector. The resulting joint exterior is also taken modulo
the original measure. -/
theorem remove_of_cut {Λ : Set ℂ} (hΛ : IsCompact Λ) (hcov : CurveCover Λ) (i : Patch) (S : Set Patch)
    (hfine : D.system.Fine (i.core \ Λ) S) :
    ExteriorMeet globalGerm (localGerm i.coreᶜ) μ.toMeasure
      (fun j : ↥(D.system.cuts i S) => localGerm j.val.coreᶜ) := by
  refine (D.correction i).recover (localGerm_le_globalGerm i.window)
    (localGerm_mono i.ring_outside) (localGerm_mono i.ring_inside)
    ((hs.plane i).mono le_rfl (localGerm_mono i.inside))
    (fun j => localGerm_mono (compl_subset_compl.mpr (j.val.inside.trans j.property.2))) ?_
  exact fun _ hf hx => D.project_ring_of_cut hs hgen hΛ hcov hfine hf hx

theorem remove (i : Patch) (c : ℂ) (S : Set Patch)
    (hfine : D.system.Fine (i.core \ sphere c r) S) :
    ExteriorMeet globalGerm (localGerm i.coreᶜ) μ.toMeasure
      (fun j : ↥(D.system.cuts i S) => localGerm j.val.coreᶜ) :=
  D.remove_of_cut hs hgen (isCompact_sphere c r) (CurveCover.sphere c r) i S hfine

end UniqueCFT.Entropy.Planar.Records
end
