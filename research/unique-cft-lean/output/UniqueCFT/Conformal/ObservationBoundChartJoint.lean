module

public import UniqueCFT.Conformal.ObservationBoundChartSignal
public import UniqueCFT.Conformal.ObservationBoundGridExtra

/-! One global finite Gaussian space for all local charts, masks,
reflected signals, and an arbitrary finite family of test truncations.
Projection recovers each local observation on the original coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- The common report space with every local model included. -/
def jointReport : G.Report :=
  G.closeWindows
    (fun n => jointBase 0 ((G.baseFamily n).append F) (hg.localFamily n))
    (fun n => ((G.baseFamily n).span_le_left F).trans
      (span_le_jointBase 0 _ (hg.localFamily n)))

theorem contains_extra (n : ℕ) : F.span ≤ ((hg.jointReport F).family n).span :=
  ((G.baseFamily n).span_le_right F).trans
    (span_le_jointFamily 0 ((G.baseFamily n).append F) (hg.localFamily n))

theorem joint_window (n : ℕ) (c : G.CellIndex) :
    StableMask ((hg.jointReport F).family n).span (G.chartWindow c) :=
  jointFamily_window 0 ((G.baseFamily n).append F) (hg.localFamily n) G.N_pos c

theorem local_stable (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) :
    StableMask (hg.localSpace n c) ((gridMask G.N G.M G.K).region S) :=
  mirrorFamily_stable 0 c (hg.localFamily n c) G.N_pos S

theorem local_mirror (n : ℕ) (c : G.CellIndex) (ho : c.val.2 ∈ ordinary G.N G.M c.val.1) :
    StableMirror (hg.localSpace n c) (reflect 0 (G.chartWidth c) c.val.2) :=
  mirrorFamily_mirror 0 c (hg.localFamily n c) G.N_pos ho

/-- Include the local vectors by extension by zero off the window. -/
def localInclusion (n : ℕ) (c : G.CellIndex) :
    hg.localSpace n c →ₗᵢ[ℝ] ((hg.jointReport F).family n).span :=
  Tiling.localInclusion 0 ((G.baseFamily n).append F) (hg.localFamily n)
    (jointBase_le_closed 0 _ _) c

theorem localInclusion_coe (n : ℕ) (c : G.CellIndex) (x : hg.localSpace n c) :
    (hg.localInclusion F n c x).val =
      extendSignal volume (measurableSet_cellWindow G.N G.M c) x.val := rfl

/-- The orthogonal projection paired with the local inclusion. -/
abbrev localReadout (n : ℕ) (c : G.CellIndex) :=
  readProjection (hg.localInclusion F n c)

theorem localReadout_signal (n : ℕ) (c : G.CellIndex) (σ : SpinConfiguration) :
    hg.localReadout F n c ((hg.jointReport F).signal n 0 (pattern (G.sites n) σ)) =
      hg.localSignal n c 0 (pattern (G.sites n) σ) := by
  have hv : FiniteDimensional ℝ (hg.localSpace n c) := inferInstance
  exact @readProjection_of_restrict Space _ volume (G.chartWindow c)
    (hg.localSpace n c) ((hg.jointReport F).family n).span hv _ (measurableSet_cellWindow G.N G.M c)
    (hg.localInclusion F n c) (hg.localInclusion_coe F n c) _ _
    (hg.restrict_signal (hg.jointReport F) n c σ)

/-- Every deterministic visible set admits the exact local coupling.
There is no independence assumption on overlapping observation windows. -/
theorem localReadout_masked (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex)
    (x : (hg.jointReport F).Sample n) :
    hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x) =
      (hg.local_stable n c S).select
        (hg.localSignal n c 0 (pattern (G.sites n) x.1) + hg.localReadout F n c x.2.1)
        (hg.localReadout F n c x.2.2) := by
  have hv : FiniteDimensional ℝ (hg.localSpace n c) := inferInstance
  exact @readProjection_report Space _ volume (G.chartWindow c) _
    (hg.localSpace n c) ((hg.jointReport F).family n).span hv _ (measurableSet_cellWindow G.N G.M c)
    (hg.localInclusion F n c) (hg.localInclusion_coe F n c)
    (hg.local_stable n c S) ((hg.jointReport F).stable n S) _ _
    (hg.restrict_signal (hg.jointReport F) n c x.1) x.2.1 x.2.2

theorem localReadout_window (n : ℕ) (c : G.CellIndex)
    (y z : ((hg.jointReport F).family n).span) :
    hg.localReadout F n c ((hg.joint_window F n c).select y z) = hg.localReadout F n c y := by
  have hv : FiniteDimensional ℝ (hg.localSpace n c) := inferInstance
  exact @readProjection_select_window Space _ volume (G.chartWindow c)
    (hg.localSpace n c) ((hg.jointReport F).family n).span hv _ (measurableSet_cellWindow G.N G.M c)
    (hg.localInclusion F n c) (hg.localInclusion_coe F n c) (hg.joint_window F n c) y z

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
