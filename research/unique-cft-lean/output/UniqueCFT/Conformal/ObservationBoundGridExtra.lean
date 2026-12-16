module

public import UniqueCFT.Conformal.ObservationBoundGrid
public import UniqueCFT.Observation.SpatialFamilyAppend
public import UniqueCFT.Observation.MaskSpaceWindow

/-! Enlarging an aligned observation by any finite family of other tests,
such as the finitely many dyadic core truncations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)
    {J : Type} (F : SpatialFamily (volume : Measure (Point 2)) J)

namespace Report

variable {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

/-- Original spatial vectors of any subfamily retain their representatives
after an arbitrary enlargement of the common report. -/
def includeFamily (n : ℕ) (hF : F.span ≤ (e.family n).span) :
    F.span →ₗᵢ[ℝ] (e.family n).span where
  toLinearMap := Submodule.inclusion hF
  norm_map' _ := rfl

theorem includeFamily_ae (n : ℕ) (hF : F.span ≤ (e.family n).span) (i : J) :
    ((e.family n).span.subtypeₗᵢ (e.includeFamily F n hF (F.vector i)) : Point 2 → ℝ)
      =ᵐ[volume] F.profile i :=
  F.vector_ae i

end Report

/-- Close a previously enlarged spatial family under all windows and
all visible-region masks in a single common report space. -/
def closeWindows {I : ℕ → Type} [∀ n, Finite (I n)]
    (U : ∀ n, SpatialFamily (volume : Measure (Point 2)) (I n))
    (hu : ∀ n, (G.baseFamily n).span ≤ (U n).span) : G.Report :=
  G.close (fun n => Tiling.windowFamily (U n) G.N G.M G.K)
    (fun n => (hu n).trans (Tiling.span_le_windowFamily _ _ _ _))

theorem closeWindows_stable {I : ℕ → Type} [∀ n, Finite (I n)]
    (U : ∀ n, SpatialFamily (volume : Measure (Point 2)) (I n))
    (hu : ∀ n, (G.baseFamily n).span ≤ (U n).span) (n : ℕ)
    (z : ↥(Tiling.grid G.N G.K)) :
    StableMask ((G.closeWindows U hu).family n).span
      (Tiling.Window (Tiling.width G.N z.val.1) G.M z.val.2) :=
  Tiling.globalFamily_window (U n) G.N_pos G.M z

variable [Finite J]

/-- Add a finite family of test directions and close under the grid masks
and the local windows. -/
def extend : G.Report :=
  G.closeWindows (fun n => (G.baseFamily n).append F) (fun n => (G.baseFamily n).span_le_left F)

theorem span_le_extend (n : ℕ) : F.span ≤ ((G.extend F).family n).span :=
  ((G.baseFamily n).span_le_right F).trans
    (Tiling.span_le_globalFamily ((G.baseFamily n).append F) G.N G.M G.K)

theorem extend_window (n : ℕ) (z : ↥(Tiling.grid G.N G.K)) :
    StableMask ((G.extend F).family n).span
      (Tiling.Window (Tiling.width G.N z.val.1) G.M z.val.2) :=
  Tiling.globalFamily_window ((G.baseFamily n).append F) G.N_pos G.M z

def extra (n : ℕ) (i : J) : ((G.extend F).family n).span :=
  (G.extend F).includeFamily F n (G.span_le_extend F n) (F.vector i)

theorem extra_ae (n : ℕ) (i : J) :
    (((G.extend F).family n).span.subtypeₗᵢ (G.extra F n i) : Point 2 → ℝ)
      =ᵐ[volume] F.profile i :=
  (G.extend F).includeFamily_ae F n (G.span_le_extend F n) i

end UniqueCFT.Observation.Spin.AlignedGrid
end
