module

public import UniqueCFT.Conformal.Deformation.PathGrid
public import UniqueCFT.Conformal.ObservationBoundDensityPath

/-! All intermediate signals are now fixed. The only remaining path
estimates are changes of one patch, with the true input held fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}

/-- Estimate on one patch in a global layer. The initial and final
likelihood parameters do not prescribe the input U. -/
def Report.FullStep (e : G.Report) {k : ℕ} (hk : 8 ≤ k)
    (hl : s.N * s.L * s.h < refinementThreshold k)
    (U : ∀ n, Pattern (G.sites n) → (e.family n).span)
    (a b : Fin 3) (i t : ℕ) (A d : ℝ) : Prop :=
  ((G.fullPath hk hl a b).path e.family).Step atTop (fun n => mass ν (G.sites n)) U
    (patchOffset (G.fullSize k) i + t) (A * (s.N * patchRadius i * d) ^ (1 - s.δ))

namespace ChartBounds

variable (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- Estimate on one patch in a chart, measured in local cell units. -/
def ChartStep {k : ℕ} (hk : 8 ≤ k)
    (hm : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (c : G.CellIndex) (S : Finset G.CellIndex) (a b : Fin 5) (t : ℕ) (A : ℝ) : Prop :=
  ((hg.chartPath hk hm c a b).path (hg.chartFamily c)).Step atTop (fun n => mass ν (G.sites n))
    (fun n => (hg.local_stable n c S).signal (hg.localSignal n c 0)) t
    (A * (s.M ^ 2 * QuantumFieldTheory.radius
      (G.chartWidth c • G.chartParameter c b - G.chartWidth c • G.chartParameter c a)) ^ (1 - s.δ))

/-- Single-patch requirements on the three families of true reports.
The common constant A may depend on the fixed refinement k. -/
structure StepBounds (k : ℕ) (A : ℝ) (hk : 8 ≤ k)
    (hl : s.N * s.L * s.h < refinementThreshold k)
    (hm : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k) : Prop where
  full : ∀ (S : Finset G.CellIndex) (a b : Fin 3) (i : ℕ), i ≤ G.K →
    ∀ t < G.fullSize k i, (hg.jointReport F).FullStep hk hl
      (fun n => ((hg.jointReport F).stable n S).signal ((hg.jointReport F).signal n 0))
      a b i t A (QuantumFieldTheory.radius
        (timeParameter (signedStep s.h b) - timeParameter (signedStep s.h a)))
  chart : ∀ c : G.CellIndex, c.val ∉ frozen G.N G.M G.K →
    ∀ (S : Finset G.CellIndex) (a b : Fin 5), ∀ t < G.chartSize k, hg.ChartStep hk hm c S a b t A
  shift : ∀ b : Fin 3, b ≠ 0 → ∀ i ≤ G.K, ∀ t < G.fullSize k i,
    (hg.jointReport F).FullStep hk hl (fun n => (hg.jointReport F).signal n b) 0 b i t A s.h

variable {hg F} {k : ℕ} {A : ℝ} {hk : 8 ≤ k}
    {hl : s.N * s.L * s.h < refinementThreshold k}
    {hm : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k}

theorem StepBounds.pathBounds (h : hg.StepBounds F k A hk hl hm) :
    hg.PathBounds F (refinementCount k) A := by
  constructor
  · intro S j i
    exact ⟨(G.fullPath hk hl i j).path (hg.jointReport F).family, G.fullSize k,
      G.fullPath_connects hk hl i j _, fun d _ => G.fullSize_le k d, h.full S i j⟩
  · intro c hc S j i
    exact ⟨(hg.chartPath hk hm c i j).path (hg.chartFamily c), G.chartSize k,
      hg.chartPath_connects hk hm c i j, G.chartSize_le k, h.chart c hc S i j⟩
  · intro j hj
    exact ⟨(G.fullPath hk hl 0 j).path (hg.jointReport F).family, G.fullSize k,
      G.fullPath_connects hk hl 0 j _, fun d _ => G.fullSize_le k d, h.shift j hj⟩

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
