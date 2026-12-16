module

public import UniqueCFT.Conformal.ObservationBoundPhysical

/-! Splitting the three quantitative inputs allows their large-size and
small-step thresholds to be chosen independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {Δ δ : ℝ}
    {f : RealTest} {j : ℕ}

/-- An estimate valid uniformly on sufficiently large aligned windows. -/
def OnReports (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (Δ : ℝ) (f : RealTest) (δ : ℝ) (j : ℕ)
    (P : ∀ s : Scale, ∀ G : AlignedGrid ν p μ Δ f s, G.ChartBounds → Prop) : Prop :=
  ∃ R ε : ℝ, 0 < ε ∧
    ∀ s : Scale, s.Calibrated Δ δ j → Observation.Window s.N s.M s.L s.h →
      R ≤ s.N → R ≤ s.M → R ≤ s.L → s.h < ε → s.M / s.N < ε →
      s.N * s.L * s.h < ε → s.M ^ 2 * s.L * s.h / s.N < ε → 1 < s.L →
      ∀ (G : AlignedGrid ν p μ Δ f s) (hg : G.ChartBounds), P s G hg

theorem OnReports.and {P Q : ∀ s : Scale, ∀ G : AlignedGrid ν p μ Δ f s, G.ChartBounds → Prop}
    (hp : OnReports ν p μ Δ f δ j P) (hq : OnReports ν p μ Δ f δ j Q) :
    OnReports ν p μ Δ f δ j (fun s G hg => P s G hg ∧ Q s G hg) := by
  obtain ⟨R, ε, he, hp⟩ := hp
  obtain ⟨T, η, ht, hq⟩ := hq
  refine ⟨max R T, min ε η, by positivity, ?_⟩
  intro s hcal hw hn hm hl hh hmn hnl hml hL G hg
  exact ⟨hp s hcal hw (le_trans (le_max_left _ _) hn) (le_trans (le_max_left _ _) hm)
    (le_trans (le_max_left _ _) hl) (hh.trans_le (min_le_left _ _)) (hmn.trans_le (min_le_left _ _))
    (hnl.trans_le (min_le_left _ _)) (hml.trans_le (min_le_left _ _)) hL G hg,
    hq s hcal hw (le_trans (le_max_right _ _) hn) (le_trans (le_max_right _ _) hm)
      (le_trans (le_max_right _ _) hl) (hh.trans_le (min_le_right _ _))
      (hmn.trans_le (min_le_right _ _)) (hnl.trans_le (min_le_right _ _))
      (hml.trans_le (min_le_right _ _)) hL G hg⟩

/-- Masked perturbations, likelihood changes on shifted inputs, and
screening may be proved separately, with independent constants. -/
theorem UniformReportBounds.of_parts
    (hp : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
      ∃ C : ℝ, 0 ≤ C ∧ OnReports ν p μ Δ f δ j fun s G hg =>
        hg.PairBounds (truncatedFamily s G.N G.K Δ f) C)
    (hb : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
      ∃ B : ℝ, OnReports ν p μ Δ f δ j fun _ _ hg =>
        hg.report.ShiftBound 1 B ∧ hg.report.ShiftBound 2 B)
    (hs : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
      ∃ J : ℝ, OnReports ν p μ Δ f δ j fun s _ hg =>
        MaskedLog.Screening s atTop hg.report.sampleMeasure hg.reportLogs (timeParameter s.h) J ∧
        MaskedLog.Screening s atTop hg.report.sampleMeasure hg.reportLogs (-timeParameter s.h) J) :
    UniformReportBounds ν p μ Δ f := by
  intro δ hδ hδ' j hj
  obtain ⟨C, hC, hp⟩ := hp δ hδ hδ' j hj
  obtain ⟨B, hb⟩ := hb δ hδ hδ' j hj
  obtain ⟨J, hs⟩ := hs δ hδ hδ' j hj
  obtain ⟨R, ε, hε, ha⟩ := hp.and (hb.and hs)
  refine ⟨C, B, J, R, ε, hC, hε, ?_⟩
  intro s hcal hw hn hm hl hh hmn hnl hml hL G hg
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅⟩ := ha s hcal hw hn hm hl hh hmn hnl hml hL G hg
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end UniqueCFT.Observation.Spin
end
