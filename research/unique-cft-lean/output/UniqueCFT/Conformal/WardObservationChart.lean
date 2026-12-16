module

public import UniqueCFT.Conformal.WardObservationMirror
public import UniqueCFT.Conformal.WardObservationProjection
public import UniqueCFT.Conformal.ObservationBoundChartSignal
public import UniqueCFT.Observation.MaskMirrorLaw

/-! Spin parity and reflection parity of the local reference reading.
The reflection acts on the infinite spin sample and is lifted from the
local readout space to an isometry of the full Gaussian report. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Mixing

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {e : G.Report} {D : e.Logs} {n : ℕ} {c : G.CellIndex} {hg : G.ChartBounds}
    {U : hg.localSpace n c →ₗᵢ[ℝ] (e.family n).span}

/-- On a cell, the two linearized parameters are the third and fourth
nonreference chart slots. -/
abbrev ReadsLocal (e : G.Report) (D : e.Logs) (hg : G.ChartBounds) (n : ℕ) (c : G.CellIndex)
    (U : hg.localSpace n c →ₗᵢ[ℝ] (e.family n).span) : Prop :=
  ((D n).contrast (timeParameter s.h)).ReadsChart (p := c)
    (mirrorFamily_stable 0 c (hg.localFamily n c) G.N_pos) U
    (fun σ => hg.localSignal n c 0 (pattern (G.sites n) σ))
    (hg.localSignal n c 3) (hg.localSignal n c 4) (mass ν (G.sites n))

/-- This argument also applies to the exceptional cells, where the
observation dose is not constant throughout the cell window. -/
theorem ReadsLocal.even (h : e.ReadsLocal D hg n c U) :
    SpinEven (noiseMean (e.noiseMeasure n) (e.increment D n c)) := by
  let τ : SpinConfiguration → SpinConfiguration := fun σ x => !σ x
  have ha (σ : SpinConfiguration) :
      hg.localSignal n c 0 (pattern (G.sites n) (τ σ)) =
      -hg.localSignal n c 0 (pattern (G.sites n) σ) :=
    linear_flipPattern (hg.localSite n c 0) (pattern _ σ)
  have he := Mixture.logContrast_even (flipPattern (G.sites n)) (mass_flipPattern ν _)
    (linear_flipPattern (hg.localSite n c 3)) (linear_flipPattern (hg.localSite n c 4))
  have hv (x : e.Sample n) :
      e.increment D n c (τ x.1, negateNoisePair (e.family n).span x.2) =
        1 * e.increment D n c x := by
    rw [one_mul]
    exact MaskedContrast.ReadsChart.even h τ ha he x
  intro σ
  exact (e.mean_increment_symmetry τ _ measurePreserving_negateNoisePair hv σ).trans (one_mul _)

theorem flipAxis_timeParameter (t : ℝ) : flipAxis 0 (timeParameter t) = -timeParameter t := by
  funext i
  by_cases h : i = 0 <;> simp [flipAxis, timeParameter, h]

/-- A local spin reflected about the actual sampled central site is
unchanged when its readout index is reflected back. -/
theorem localSpin_reflected (G : AlignedGrid ν p μ Δ f s) (n : ℕ) (c : G.CellIndex)
    (σ : SpinConfiguration) (j : Index) :
    G.localSpin n c (σ ∘ siteReflection ((G.sampler n).site (gridCenter G.N c)) 0)
        (mirrorIndex 0 (evenIndex (centerLabel G.N (G.m n) c.val.1 c.val.2)) j) =
      G.localSpin n c σ j := by
  have hc : (G.sampler n).site (gridCenter G.N c) =
      evenIndex (centerLabel G.N (G.m n) c.val.1 c.val.2) :=
    sampleSite_gridCenter G.N_pos (G.divisible n) _
  simp only [localSpin, spinValue, Function.comp_apply, hc, siteReflection_eq, mirrorIndex_twice]

/-- The reflected spin law is used only after projection onto the finite
pattern. This is valid even for a highly asymmetric finite covering set. -/
theorem ReadsLocal.odd (h : e.ReadsLocal D hg n c U)
    (ho : c.val.2 ∈ ordinary G.N G.M c.val.1) :
    ∃ i, ∀ σ, noiseMean (e.noiseMeasure n) (e.increment D n c)
      (σ ∘ siteReflection ((G.sampler n).site (gridCenter G.N c)) i) =
        -noiseMean (e.noiseMeasure n) (e.increment D n c) σ := by
  let o := (G.sampler n).site (gridCenter G.N c)
  let τ : SpinConfiguration → SpinConfiguration := fun σ => σ ∘ siteReflection o 0
  let m := mirrorFamily_mirror 0 c (hg.localFamily n c) G.N_pos ho
  have hv (x : e.Sample n) :
      e.increment D n c (τ x.1, liftNoisePair U m.isometry x.2) =
        -1 * e.increment D n c x := by
    rw [neg_one_mul]
    exact MaskedContrast.chart_odd_joint_law (f := τ) (b := timeParameter s.h)
      (Δ := Δ) h G.mesh G.width G.radius hg.small (G.positive n) (G.divisible n)
      (timeParameter_sq _) (flipAxis_timeParameter _) ho (mass_nonneg ν _)
      (measurePreserving_pattern ν _) (hg.representsInput n c ho) (hg.representsChart n c ho 3)
      (hg.representsChart n c ho 4) m (measurePreserving_pattern_mirror ν _ o 0)
      (localSpin_reflected G n c) x
  refine ⟨0, fun σ => ?_⟩
  exact (e.mean_increment_symmetry τ _ (measurePreserving_liftNoisePair U m.isometry) hv σ).trans
    (neg_one_mul _)

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
