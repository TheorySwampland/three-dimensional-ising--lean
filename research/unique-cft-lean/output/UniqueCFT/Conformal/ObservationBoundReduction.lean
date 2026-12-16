module

public import UniqueCFT.Conformal.ObservationBoundScreenGrid
public import UniqueCFT.Conformal.ObservationBoundRangeAligned
public import UniqueCFT.Conformal.ObservationBoundDensityPath
public import UniqueCFT.Conformal.ObservationBoundCriterion
import UniqueCFT.Field.Similarity
import UniqueCFT.Lattice.TwoPoint.Full

/-! Screening at every order for the actual spin experiment. Consequently
only local deformation paths are required for the conformal conclusion.
No estimate on a continuum likelihood is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {K : CorrelationKernel} {a : ℕ → ℝ}

/-- Uniform in the test, auxiliary finite family and deterministic
mask. The single constant works simultaneously for both signs. -/
theorem exists_screening
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : RealTest} {s : Scale}, s.j = j → 512 ≤ s.M →
      ∀ (G : AlignedGrid ν p μ Δ f s) (hg : G.ChartBounds)
        {J : Type} [Finite J] (F : SpatialFamily (volume : Measure (Point 2)) J),
        MaskedLog.Screening s atTop (hg.jointReport F).sampleMeasure (hg.logs F)
          (timeParameter s.h) B ∧
        MaskedLog.Screening s atTop (hg.jointReport F).sampleMeasure (hg.logs F)
          (-timeParameter s.h) B := by
  have hsim := similarity_covariant (ν := ν) hμ hs hK
  obtain ⟨hlo, hhi⟩ := TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK
  obtain ⟨B, hB, hb⟩ := AlignedGrid.exists_band_decay (ν := ν) hμ hs hlo.le
    (by linarith) (Nat.cast_nonneg j)
  refine ⟨B, hB, ?_⟩
  intro f s hj hM G hg J _ F
  have h (k : Fin 3) := hg.screening_of_band F hM hK hsim k (B := B) (by
    intro c hc S
    rw [hj]
    exact hb G hg hM (hg.jointReport F) c hc S k 0)
  refine ⟨h 1, ?_⟩
  have he : timeParameter (signedStep s.h 2) = -timeParameter s.h := by
    change timeParameter (-s.h) = _
    rw [timeParameter, timeParameter, neg_smul]
  exact he ▸ h 2

/-- The two kinds of physical patch path, with shifted and unshifted
inputs. The patch count and local modulus are independent of the
macroscopic window. -/
def UniformPathBounds (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (Δ : ℝ) (f : RealTest) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ OnReports ν p μ Δ f δ j fun s G hg =>
      hg.PathBounds (truncatedFamily s G.N G.K Δ f) C A

theorem UniformPathBounds.report (h : UniformPathBounds ν p μ Δ f)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) : UniformReportBounds ν p μ Δ f := by
  intro δ hδ hδ' j hj
  obtain ⟨C, A, hC, hA, R, ε, hε, hp⟩ := h δ hδ hδ' j hj
  obtain ⟨B, _, hb⟩ := exists_screening (ν := ν) hμ hs hK j
  refine ⟨C * A, C * A, B, max R 512, ε, mul_nonneg hC hA, hε, ?_⟩
  intro s hcal hw hn hm hl hh hmn hnl hml hL G hg
  have hpath := hp s hcal hw ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hm)
    ((le_max_left _ _).trans hl) hh hmn hnl hml hL G hg
  obtain ⟨hplus, hminus⟩ := hb hcal.order ((le_max_right _ _).trans hm) G hg
    (truncatedFamily s G.N G.K Δ f)
  exact ⟨hpath.pairBounds hA, hpath.shiftBound hA 1 (by decide),
    hpath.shiftBound hA 2 (by decide), hplus, hminus⟩

/-- Uniform physical deformation paths suffice for conformal covariance
of a scale-covariant magnetic subsequential limit. -/
theorem conformal_of_path_bounds
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K)
    (h : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      (∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) →
        UniformPathBounds ν p μ Δ f) :
    IsConformallyCovariant Δ K :=
  conformal_of_report_bounds (ν := ν) hμ hs hK
    (fun f hf hh => (h f hf hh).report hμ hs hK)

end UniqueCFT.Observation.Spin
end
