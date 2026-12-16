module

public import UniqueCFT.Conformal.ObservationBoundBall
public import UniqueCFT.Observation.CellBudget
import UniqueCFT.Lattice.TwoPoint.Full

/-! Realizing the Ward argument by finite observations. Bounds on the
microscopic models, together with convergence of the cosine expectation,
suffice without any continuum likelihood or continuum masked law. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Observation

/-- Microscopic observations for every sufficiently large window. The
constants can depend on the test, the Hölder loss and the screening order.
They are fixed before the mesoscopic parameters are selected. -/
def GridBound (Δ : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
    ∃ (c : GridConstant) (R ε : ℝ), 0 < ε ∧
      ∀ s : Scale, s.Calibrated Δ δ j → Window s.N s.M s.L s.h →
        R ≤ s.N → R ≤ s.M → R ≤ s.L → s.h < ε → s.M / s.N < ε →
        s.N * s.L * s.h < ε → s.M ^ 2 * s.L * s.h / s.N < ε →
        Nonempty (GridWitness s c (G s.N s.h))

/-- Calibration keeps the exponent of the ball estimate fixed, so the
same table constant works for the entire observation regime. -/
theorem GridBound.table {Δ : ℝ} {G : ℝ → ℝ → ℝ} (hg : GridBound Δ G)
    (hhi : Δ < 1) : TableBound Δ G := by
  intro δ hδ hδ' j hj
  obtain ⟨c, R, ε, hε, h⟩ := hg δ hδ hδ' j hj
  refine ⟨c.tableBound (3 - Δ), R, ε, le_trans (by norm_num) (c.tableBound_ge _), hε, ?_⟩
  intro s hs hw hn hm hl hh hmn hnL hmL
  obtain ⟨d⟩ := h s hs hw hn hm hl hh hmn hnL hmL
  rw [← hs.inner]
  exact d.exists_table (by rw [hs.inner]; linarith)

end Observation

/-- Only compact tests in one fixed ball need a realization by finite
observations. Their limiting Gaussian variance does not depend on the grid. -/
def CosineObservationGridsInBall (Δ : ℝ) (μ : FieldLaw) (R : ℝ) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    (∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < R ^ 2) → ∃ V : ℝ,
      Observation.GridBound Δ (fun N h =>
        observationAttenuation Δ V N * cosineVariation Δ μ f h)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ R : ℝ}

theorem CosineObservationGridsInBall.tables (hg : CosineObservationGridsInBall Δ μ R)
    (hhi : Δ < 1) : CosineObservationTablesInBall Δ μ R := by
  intro f hf hR
  obtain ⟨V, h⟩ := hg f hf hR
  exact ⟨V, h.table hhi⟩

/-- The same field supplying the microscopic limit and its separated
moments satisfies conformal covariance once the observation inputs hold. -/
theorem CosineObservationGridsInBall.conformal (hg : CosineObservationGridsInBall Δ μ R)
    (hR : 0 < R) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K := by
  obtain ⟨_, hhi⟩ := TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK
  exact (hg.tables (hhi.trans (by norm_num))).conformal hR hμ hs hK

end UniqueCFT
