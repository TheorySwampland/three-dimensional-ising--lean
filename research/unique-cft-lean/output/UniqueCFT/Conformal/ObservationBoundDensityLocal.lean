module

public import UniqueCFT.Conformal.ObservationBoundDensityLogs

/-! The actual chart report under a deterministic mask. Its law is the
Gaussian mixture whose input signal is the visible part of the reference
chart signal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- Input density in a chart after revealing S, before deformation. -/
def localMaskedDensity (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) :
    hg.localSpace n c → ℝ :=
  Mixture.density (mass ν (G.sites n)) ((hg.local_stable n c S).signal (hg.localSignal n c 0))

theorem localMasked_isDensity (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) :
    IsDensity (stdGaussian (hg.localSpace n c)) (hg.localMaskedDensity n c S) :=
  Mixture.isDensity _ _ (mass_nonneg ν _) (mass_sum ν _)

set_option maxHeartbeats 600000 in
theorem measurePreserving_localMasked (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) :
    MeasurePreserving
      (fun x => hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x))
      ((hg.jointReport F).sampleMeasure n)
      (densityMeasure (stdGaussian (hg.localSpace n c)) (hg.localMaskedDensity n c S)) := by
  have hv : FiniteDimensional ℝ (hg.localSpace n c) := inferInstance
  have hp := @measurePreserving_readProjection_pair (hg.localSpace n c)
    ((hg.jointReport F).family n).span _ _ _ _ hv _ (hg.localInclusion F n c) _ _ _ _
  simp only [hg.localReadout_masked F n c S]
  exact (hg.local_stable n c S).measurePreserving_report_of_noise (hg.localSignal n c 0)
    (mass_nonneg ν _) (measurePreserving_pattern ν (G.sites n))
    hp

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
