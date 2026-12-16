module

public import UniqueCFT.Conformal.ObservationBoundDensityLocal

/-! Restriction of the original three global models to a chart window.
These signals and the five chart models live in the same finite Gaussian
space, so their moment tensors can be compared in any one basis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds)

/-- The physical site profile restricted to the chart window. -/
def restrictedSite (n : ℕ) (c : G.CellIndex) (j : Fin 3) (z : ↥(G.sites n)) :
    hg.localSpace n c :=
  (mirrorFamily (M := G.M) 0 c (hg.localFamily n c)).vector (none, false, Sum.inr (some (j, z)))

theorem restrictedSite_ae (n : ℕ) (c : G.CellIndex) (j : Fin 3) (z : ↥(G.sites n)) :
    ⇑(hg.restrictedSite n c j z).val =ᵐ[volume.restrict (G.chartWindow c)]
      siteProfile ν p (G.sampler n) G.dose Δ (signedStep s.h j) z.val :=
  (mirrorFamily (M := G.M) 0 c (hg.localFamily n c)).vector_ae _

def restrictedSignal (n : ℕ) (c : G.CellIndex) (j : Fin 3) :
    Pattern (G.sites n) → hg.localSpace n c :=
  Signal.linear (hg.restrictedSite n c j) value

def restrictedDensity (n : ℕ) (c : G.CellIndex) (j : Fin 3) : hg.localSpace n c → ℝ :=
  Mixture.density (mass ν (G.sites n)) (hg.restrictedSignal n c j)

theorem restrictedDensity_isDensity (n : ℕ) (c : G.CellIndex) (j : Fin 3) :
    IsDensity (stdGaussian (hg.localSpace n c)) (hg.restrictedDensity n c j) :=
  Mixture.isDensity _ _ (mass_nonneg ν _) (mass_sum ν _)

theorem restrictedSite_zero (n : ℕ) (c : G.CellIndex) :
    hg.restrictedSite n c 0 = hg.localSite n c 0 := by
  funext z
  apply Subtype.ext
  apply Lp.ext
  refine (hg.restrictedSite_ae n c 0 z).trans ?_
  rw [← show G.chartSiteProfile n c 0 z = siteProfile ν p (G.sampler n) G.dose Δ
    (signedStep s.h 0) z.val from G.chartSiteProfile_zero n c z]
  exact (hg.localSite_ae n c 0 z).symm

theorem restrictedDensity_zero (n : ℕ) (c : G.CellIndex) :
    hg.restrictedDensity n c 0 = hg.localDensity n c 0 := by
  rw [restrictedDensity, restrictedSignal, hg.restrictedSite_zero]
  rfl

variable {J : Type} [Finite J] (F : SpatialFamily (volume : Measure (Point 2)) J)

theorem localReadout_site (n : ℕ) (c : G.CellIndex) (j : Fin 3) (z : ↥(G.sites n)) :
    hg.localReadout F n c ((hg.jointReport F).site n j z) = hg.restrictedSite n c j z := by
  have hv : FiniteDimensional ℝ (hg.localSpace n c) := inferInstance
  exact @readProjection_of_restrict Space _ volume (G.chartWindow c)
    (hg.localSpace n c) ((hg.jointReport F).family n).span hv _ (measurableSet_cellWindow G.N G.M c)
    (hg.localInclusion F n c) (hg.localInclusion_coe F n c) _ _
    (Filter.EventuallyEq.trans (ae_restrict_of_ae ((hg.jointReport F).signalVectors n j z))
      (hg.restrictedSite_ae n c j z).symm)

theorem localReadout_restrictedSignal (n : ℕ) (c : G.CellIndex) (j : Fin 3)
    (σ : Pattern (G.sites n)) :
    hg.localReadout F n c ((hg.jointReport F).signal n j σ) = hg.restrictedSignal n c j σ := by
  simp only [Report.signal, restrictedSignal, Signal.linear, map_sum, map_smul,
    hg.localReadout_site F n c j]

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
