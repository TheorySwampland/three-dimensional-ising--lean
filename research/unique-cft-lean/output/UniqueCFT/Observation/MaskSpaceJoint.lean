module

public import UniqueCFT.Observation.MaskSpaceWindow
public import UniqueCFT.Observation.MaskReadoutLocal

/-! Assemble arbitrary global profiles and all local boxes in one
finite-dimensional report. The construction also allows a larger
ambient space containing additional test directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory

/-- The window assigned to a physical position. -/
def cellWindow (N M : ℕ) (p : Position) : Set Space :=
  Window (width N p.1) M p.2

theorem measurableSet_cellWindow (N M : ℕ) (p : Position) :
    MeasurableSet (cellWindow N M p) := measurableSet_window _ _ _

variable {N M K : ℕ} {I : Type*} {J : ↥(grid N K) → Type*} (a : Fin 3)
    (F : SpatialFamily (volume : Measure Space) I)
    (G : ∀ p : ↥(grid N K), SpatialFamily (volume.restrict (cellWindow N M p)) (J p))

/-- Profiles to include before closing under the global cuts. -/
abbrev jointBase :=
  F.withLocal (fun p : ↥(grid N K) => cellWindow N M p)
    (fun p => measurableSet_cellWindow N M p) (fun p => mirrorFamily a p (G p))

/-- The full finite common space, stable under each observation mask
and the restriction to every local window. -/
abbrev jointFamily := globalFamily (jointBase a F G) N M K

theorem span_le_jointBase : F.span ≤ (jointBase a F G).span :=
  F.span_le_withLocal _ _ _

theorem span_le_jointFamily : F.span ≤ (jointFamily a F G).span :=
  (span_le_jointBase a F G).trans (span_le_globalFamily _ _ _ _)

theorem jointFamily_window (hN : 0 < N) (p : ↥(grid N K)) :
    StableMask (jointFamily a F G).span (cellWindow N M p) :=
  globalFamily_window (jointBase a F G) hN M p

theorem jointFamily_stable (hN : 0 < N) (S : Finset ↥(grid N K)) :
    StableMask (jointFamily a F G).span ((gridMask N M K).region S) :=
  globalFamily_stable (jointBase a F G) hN M S

variable {W : Submodule ℝ (Lp ℝ 2 (volume : Measure Space))}

/-- Embed a local signal in any ambient space containing the assembled
profiles. The same inclusion is used for every mask of that window. -/
def localInclusion (hw : (jointBase a F G).span ≤ W) (p : ↥(grid N K)) :
    (mirrorFamily a p (G p)).span →ₗᵢ[ℝ] W :=
  let U := F.localEmbedding (fun q : ↥(grid N K) => cellWindow N M q)
    (fun q => measurableSet_cellWindow N M q) (fun q => mirrorFamily a q (G q)) p
  { toLinearMap := (Submodule.inclusion hw).comp U.toLinearMap
    norm_map' := fun x => U.norm_map x }

theorem localInclusion_coe (hw : (jointBase a F G).span ≤ W) (p : ↥(grid N K))
    (x : (mirrorFamily a p (G p)).span) :
    (localInclusion a F G hw p x).val = extendSignal volume (measurableSet_cellWindow N M p) x.val :=
  rfl

/-- The unprojected base signal retains its physical representative
when read back on the local window. -/
theorem localInclusion_ae (hw : (jointBase a F G).span ≤ W) (p : ↥(grid N K)) (j : J p) :
    ⇑(localInclusion a F G hw p ((mirrorFamily a p (G p)).vector (none, false, j))).val
      =ᵐ[volume.restrict (cellWindow N M p)] (G p).profile j :=
  (extendSignal_restrict (measurableSet_cellWindow N M p) _).trans
    (mirrorFamily_vector_ae a p (G p) j)

/-- The minimal common closed report is one permissible ambient space. -/
theorem jointBase_le_closed : (jointBase a F G).span ≤ (jointFamily a F G).span :=
  span_le_globalFamily _ _ _ _

variable [∀ p, Finite (J p)] [FiniteDimensional ℝ W]

theorem localInclusion_select (hN : 0 < N) (hw : (jointBase a F G).span ≤ W)
    (p : ↥(grid N K)) (S : Finset ↥(grid N K))
    (hk : StableMask W ((gridMask N M K).region S)) (y z : W) :
    readProjection (localInclusion a F G hw p) (hk.select y z) =
      (mirrorFamily_stable a p (G p) hN S).select
        (readProjection (localInclusion a F G hw p) y)
        (readProjection (localInclusion a F G hw p) z) := by
  have hv : FiniteDimensional ℝ (mirrorFamily a p (G p)).span := inferInstance
  exact @readProjection_select_of_extend Space _ volume (cellWindow N M p) _
    (mirrorFamily a p (G p)).span W hv _ (measurableSet_cellWindow N M p) _
    (localInclusion_coe a F G hw p) (mirrorFamily_stable a p (G p) hN S) hk y z

theorem localInclusion_window (hw : (jointBase a F G).span ≤ W) (p : ↥(grid N K))
    (hk : StableMask W (cellWindow N M p)) (y z : W) :
    readProjection (localInclusion a F G hw p) (hk.select y z) =
      readProjection (localInclusion a F G hw p) y := by
  have hv : FiniteDimensional ℝ (mirrorFamily a p (G p)).span := inferInstance
  exact @readProjection_select_window Space _ volume (cellWindow N M p)
    (mirrorFamily a p (G p)).span W hv _ (measurableSet_cellWindow N M p) _
    (localInclusion_coe a F G hw p) hk y z

end UniqueCFT.Observation.Tiling
end
