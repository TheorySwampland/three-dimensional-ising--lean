module

public import UniqueCFT.Conformal.ObservationBoundFinite
public import UniqueCFT.Conformal.ObservationBoundGridLimit
public import UniqueCFT.Conformal.ObservationBoundDensityPairs
public import UniqueCFT.Conformal.WardObservationEstimate
import UniqueCFT.Lattice.TwoPoint.Full

/-! The remaining analytic estimates refer to a fixed, explicitly
constructed finite-dimensional observation of the lattice. The three
global and five local parameter labels suffice, and no continuum density
or independent limiting log likelihood appears. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {K : CorrelationKernel} {C B J : ℝ}

namespace AlignedGrid.ChartBounds

variable (hg : G.ChartBounds)

/-- The finite-dimensional Gaussian experiment for the Ward estimate,
including all necessary test truncations and all observation masks. -/
abbrev report := hg.jointReport (truncatedFamily s G.N G.K Δ f)

/-- The values of the masked log likelihood at the finite parameter labels. -/
abbrev reportLogs : hg.report.Logs := hg.logs (truncatedFamily s G.N G.K Δ f)

/-- The quantitative inputs for one microscopic experiment. Both signs
are retained until after screening. -/
structure ReportBounds (C B J : ℝ) : Prop where
  pairs : hg.PairBounds (truncatedFamily s G.N G.K Δ f) C
  shiftPlus : hg.report.ShiftBound 1 B
  shiftMinus : hg.report.ShiftBound 2 B
  screenPlus : MaskedLog.Screening s atTop hg.report.sampleMeasure hg.reportLogs
    (timeParameter s.h) J
  screenMinus : MaskedLog.Screening s atTop hg.report.sampleMeasure hg.reportLogs
    (-timeParameter s.h) J

variable {hg}

/-- Fill the aligned report estimates. The extension is used only to
apply the log estimates on a parameter ball. All observed likelihoods
and differences are unchanged at the original parameters. -/
theorem ReportBounds.estimates (h : hg.ReportBounds C B J)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3/2) (hβ : s.β = 3 - Δ) (hδ : s.δ < 1)
    (hL : 1 < s.L) (hC : 0 ≤ C) (b : ℝ) :
    Nonempty (hg.report.Estimates (finiteLikelihoodCost C B J s.δ) (15 * C * 2 ^ (1 - s.δ))
      (ballCost K Δ ‖f.toBoundedContinuousFunction‖) b) := by
  obtain ⟨D, ha, hd, hdef⟩ := h.pairs.extend hC hδ (2 * (s.h * s.L))
  obtain ⟨hB, hC', hD, hJ⟩ := finiteLikelihoodCost_bounds C B J s.δ
  refine ⟨hg.estimates (b := b) (F := truncatedFamily s G.N G.K Δ f) (D := D)
    hg.contains_truncations hf hs hK hlo hhi hβ hδ.le hL le_rfl (by positivity)
    le_rfl hC' hD hJ hd ?_ hdef ?_ ?_ (h.shiftPlus.mono hB) (h.shiftMinus.mono hB)⟩
  · exact Eventually.of_forall (readsLocal_of_agreement ha)
  · exact Report.screening_of_agreement ha (Or.inl rfl) h.screenPlus
  · exact Report.screening_of_agreement ha (Or.inr rfl) h.screenMinus

end AlignedGrid.ChartBounds

/-- Uniformity in large and thin macroscopic windows. Constants may
depend on the compact test, loss and screening order. For each window,
the exact same aligned experiment is used in every estimate. -/
def UniformReportBounds (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (Δ : ℝ) (f : RealTest) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
    ∃ C B J R ε : ℝ, 0 ≤ C ∧ 0 < ε ∧
      ∀ s : Scale, s.Calibrated Δ δ j → Observation.Window s.N s.M s.L s.h →
        R ≤ s.N → R ≤ s.M → R ≤ s.L → s.h < ε → s.M / s.N < ε →
        s.N * s.L * s.h < ε → s.M ^ 2 * s.L * s.h / s.N < ε → 1 < s.L →
        ∀ (G : AlignedGrid ν p μ Δ f s) (hg : G.ChartBounds), hg.ReportBounds C B J

variable {a : ℕ → ℝ}

theorem UniformReportBounds.aligned (h : UniformReportBounds ν p μ Δ f)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K)
    (hf : ∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) :
    AlignedEstimates ν p μ Δ f := by
  obtain ⟨hlo, hhi⟩ := TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK
  intro b hb δ hδ hδ' j hj
  obtain ⟨C, B, J, R, ε, hC, hε, hu⟩ := h δ hδ hδ' j hj
  refine ⟨finiteLikelihoodCost C B J δ, 15 * C * 2 ^ (1 - δ),
    ballCost K Δ ‖f.toBoundedContinuousFunction‖, R, ε, hε, ?_⟩
  intro s hcal hw hn hm hl hh hmn hnl hml hsmall hlarge _ G hthin
  have hL : 1 < s.L := by linarith
  let hg : G.ChartBounds := ⟨hthin, hsmall⟩
  have he := hu s hcal hw hn hm hl hh hmn hnl hml hL G hg
  refine ⟨hg.report, ?_⟩
  rw [← hcal.loss]
  exact he.estimates (inside_half hf) hs hK (by linarith) (by linarith) hcal.inner
    (by linarith [hcal.loss]) hL hC b

/-- A direct implication for the supplied critical scaling limit. Both
dimension inequalities, the spatial mixing bounds, the positive mesh
subsequence, and the variation argument have already been established. -/
theorem conformal_of_report_bounds
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K)
    (h : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      (∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) →
        UniformReportBounds ν p μ Δ f) :
    IsConformallyCovariant Δ K :=
  conformal_of_aligned_estimates (ν := ν) hμ hs hK
    (fun f hf hh => (h f hf hh).aligned hμ hs hK hh)

end UniqueCFT.Observation.Spin
end
