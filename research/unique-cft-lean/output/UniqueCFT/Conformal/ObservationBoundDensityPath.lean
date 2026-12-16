module

public import UniqueCFT.Conformal.ObservationBoundDensityLocal
public import UniqueCFT.Conformal.ObservationBoundDensityPairs
public import UniqueCFT.Conformal.ObservationBoundDensityShift
public import UniqueCFT.Observation.Entropy.Path

/-! Reduction of the full, shifted and chart log estimates to individual
patch changes. An enlarged finite report may be selected separately for
each path, without changing the physical sample used for its endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Mixture
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- C controls the number of patches and A the size of the local
logarithmic change in patch units. -/
structure PathBounds (C A : ℝ) : Prop where
  full : ∀ (S : Finset G.CellIndex) (j k : Fin 3),
    LayerPath atTop (fun n => mass ν (G.sites n))
      (fun n => ((hg.jointReport F).stable n S).signal ((hg.jointReport F).signal n 0))
      (fun n => (hg.jointReport F).signal n k) (fun n => (hg.jointReport F).signal n j)
      C A s.N (QuantumFieldTheory.radius (timeParameter (signedStep s.h j) -
        timeParameter (signedStep s.h k))) s.δ G.K
  chart : ∀ c : G.CellIndex, c.val ∉ frozen G.N G.M G.K →
    ∀ (S : Finset G.CellIndex) (j k : Fin 5),
    WindowPath atTop (fun n => mass ν (G.sites n))
      (fun n => (hg.local_stable n c S).signal (hg.localSignal n c 0))
      (fun n => hg.localSignal n c k) (fun n => hg.localSignal n c j)
      C A s.M (QuantumFieldTheory.radius (G.chartWidth c • G.chartParameter c j -
        G.chartWidth c • G.chartParameter c k)) s.δ
  shift : ∀ j : Fin 3, j ≠ 0 →
    LayerPath atTop (fun n => mass ν (G.sites n))
      (fun n => (hg.jointReport F).signal n j)
      (fun n => (hg.jointReport F).signal n 0) (fun n => (hg.jointReport F).signal n j)
      C A s.N s.h s.δ G.K

variable {hg F} {C A : ℝ}

theorem PathBounds.pairBounds (h : hg.PathBounds F C A) (hA : 0 ≤ A) :
    hg.PairBounds F (C * A) := by
  constructor
  · intro S j k
    have hc := (h.full S j k).change hA s.hN (Real.sqrt_nonneg _) s.hδ
    rw [show (2 : ℝ) ^ G.K = s.L from G.radius] at hc
    exact hc.on_report (Eventually.of_forall fun n =>
      (hg.jointReport F).measurePreserving_maskedInput n S 0)
  · intro c hcf S j k
    have hc := (h.chart c hcf S j k).change hA s.hM (Real.sqrt_nonneg _) s.hδ
    exact hc.on_report (Eventually.of_forall fun n => hg.measurePreserving_localMasked F n c S)

theorem PathBounds.shiftBound (h : hg.PathBounds F C A) (hA : 0 ≤ A) (j : Fin 3) (hj : j ≠ 0) :
    (hg.jointReport F).ShiftBound j (C * A) := by
  have hc := (h.shift j hj).change hA s.hN s.hh.le s.hδ
  rw [show (2 : ℝ) ^ G.K = s.L from G.radius] at hc
  exact hc.on_report (Eventually.of_forall fun n =>
    (hg.jointReport F).measurePreserving_observation n j)

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
