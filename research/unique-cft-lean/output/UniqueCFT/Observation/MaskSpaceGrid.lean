module

public import UniqueCFT.Observation.MaskSpaceMirror
public import UniqueCFT.Observation.MaskReport
public import UniqueCFT.Observation.MaskReflection
public import UniqueCFT.Observation.MaskMirrorSignal

/-! Finite-dimensional realizations of the spatial masks on a physical
grid. One common space works for every revelation order and both signs
of the deformation. Each ordinary local window additionally carries its
mirror action. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory Finset

variable {N M K : ℕ} {I : Type*}

/-- The visible regions are closed under intersections, exactly, with
the same frozen boundary in each region. -/
theorem gridMask_region_inter (hN : 0 < N) (M : ℕ) (S T : Finset ↥(grid N K)) :
    (gridMask N M K).region S ∩ (gridMask N M K).region T =
      (gridMask N M K).region (S ∩ T) := by
  ext x
  constructor
  · rintro ⟨hs, ht⟩
    rcases (gridMask N M K).mem_region.mp hs with hb | ⟨p, hps, hx⟩
    · exact (gridMask N M K).mem_region.mpr (Or.inl hb)
    apply (mem_gridMask_iff hN hx).mpr
    exact ((mem_gridMask_iff hN hx).mp ht).imp_right fun hpt => mem_inter.mpr ⟨hps, hpt⟩
  · intro h
    exact ⟨(gridMask N M K).region_mono inter_subset_left h,
      (gridMask N M K).region_mono inter_subset_right h⟩

variable {μ : Measure Space}

/-- Original profiles first, then all their visible pieces. The same
construction applies to global and local volume. -/
abbrev gridFamily (F : SpatialFamily μ I) (N M K : ℕ) :
    SpatialFamily μ (Option (Finset ↥(grid N K)) × I) :=
  F.masked (gridMask N M K).region (measurableSet_gridMask_region M)

theorem gridFamily_stable (F : SpatialFamily μ I) (hN : 0 < N)
    (M : ℕ) (S : Finset ↥(grid N K)) :
    StableMask (gridFamily F N M K).span ((gridMask N M K).region S) :=
  F.masked_stable _ (measurableSet_gridMask_region M)
    (fun i j => ⟨_, gridMask_region_inter hN M i j⟩) S

/-- The unmasked vectors retain their original almost-everywhere
representatives in the enlarged finite-dimensional observation space. -/
theorem gridFamily_vector_ae (F : SpatialFamily μ I) (N M K : ℕ) (i : I) :
    (((gridFamily F N M K).vector (none, i)).val : Space → ℝ) =ᵐ[μ] F.profile i :=
  F.vector_ae i

variable (a : Fin 3) (p : ↥(grid N K))
    (F : SpatialFamily (windowMeasure (width N p.val.1) M p.val.2) I)

/-- A local report space with one additional reflected copy of each
profile, before applying the finite family of masks. -/
abbrev mirrorFamily :=
  gridFamily (F.mirrored (measurePreserving_window a (width N p.val.1) M p.val.2)) N M K

theorem mirrorFamily_stable (hN : 0 < N) (S : Finset ↥(grid N K)) :
    StableMask (mirrorFamily a p F).span ((gridMask N M K).region S) :=
  gridFamily_stable _ hN M S

theorem mirrorFamily_mirror (hN : 0 < N) (ho : p.val.2 ∈ ordinary N M p.val.1) :
    StableMirror (mirrorFamily a p F).span (reflect a (width N p.val.1) p.val.2) :=
  F.mirrored_masked_stable (measurePreserving_window a (width N p.val.1) M p.val.2)
    _ (measurableSet_gridMask_region M) (reflect_twice _ _ _)
    (fun j => ⟨_, gridMask_mirror_ae hN a p ho j⟩)

theorem mirrorFamily_vector_ae (i : I) :
    (((mirrorFamily a p F).vector (none, false, i)).val : Space → ℝ)
      =ᵐ[windowMeasure (width N p.val.1) M p.val.2] F.profile i :=
  F.vector_ae i

end UniqueCFT.Observation.Tiling
end
