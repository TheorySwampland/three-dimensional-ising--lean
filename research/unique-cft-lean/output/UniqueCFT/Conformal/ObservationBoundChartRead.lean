module

public import UniqueCFT.Conformal.ObservationBoundDensityLogs
public import UniqueCFT.Conformal.WardObservationChart

/-! Identify the two signed local likelihoods on the actual coupled
observation. The finite-dimensional projection and the mask switch
commute, including for masks used on exceptional cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- Identification of the five local model slots suffices to evaluate
every signed corrected increment on the original pair of Gaussian samples. -/
theorem readsLocal_of_chart {D : (hg.jointReport F).Logs} (n : ℕ) (c : G.CellIndex)
    (hc : c.val ∉ frozen G.N G.M G.K)
    (h : ∀ S : Finset G.CellIndex, ∀ j : Fin 5,
      (D n).chart c ((gridMask G.N G.M G.K).region S) (G.chartWidth c • G.chartParameter c j) =
        fun x => Real.log (hg.localDensity n c j
          (hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x)))) :
    (hg.jointReport F).ReadsLocal D hg n c (hg.localInclusion F n c) := by
  intro S x
  simp only [MaskedLog.corrected_eq _ _ hc, signedContrast, Pi.sub_apply,
    ← (G.chartParameter_signed c).1, ← (G.chartParameter_signed c).2, h S 3, h S 4,
    hg.localReadout_masked]
  rfl

/-- The physical models supply the reading used by the parity and
spatial mixing estimates. Frozen cells have zero contribution and do
not require a model identification. -/
theorem readsLocal (n : ℕ) (c : G.CellIndex) (hc : c.val ∉ frozen G.N G.M G.K) :
    (hg.jointReport F).ReadsLocal (hg.logs F) hg n c (hg.localInclusion F n c) :=
  hg.readsLocal_of_chart F n c hc (hg.logs_chart F n c)

/-- Localized contrast prior to linearizing the chart parameter. -/
theorem localized_contrast (n : ℕ) (c : G.CellIndex) (hc : c.val ∉ frozen G.N G.M G.K)
    (S : Finset G.CellIndex) (x : (hg.jointReport F).Sample n) :
    ((hg.logs F n).contrast (timeParameter s.h)).localized c ((gridMask G.N G.M G.K).region S) x =
      Mixture.logContrast (mass ν (G.sites n)) (hg.localSignal n c 1) (hg.localSignal n c 2)
        ((hg.local_stable n c S).select
          (hg.localSignal n c 0 (pattern (G.sites n) x.1) + hg.localReadout F n c x.2.1)
          (hg.localReadout F n c x.2.2)) := by
  simp only [MaskedLog.localized_eq _ _ hc, exactContrast, Pi.sub_apply,
    ← (G.chartParameter_exact c).1, ← (G.chartParameter_exact c).2,
    hg.logs_chart F n c S 1, hg.logs_chart F n c S 2, hg.localReadout_masked]
  rfl

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
