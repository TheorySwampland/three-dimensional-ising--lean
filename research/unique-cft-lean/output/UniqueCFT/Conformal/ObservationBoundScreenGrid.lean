module

public import UniqueCFT.Conformal.ObservationBoundScreenBox
public import UniqueCFT.Conformal.ObservationBoundRangeSupport
public import UniqueCFT.Conformal.ObservationBoundChartProjection
public import UniqueCFT.Conformal.ObservationBoundChartLog
public import UniqueCFT.Observation.Entropy.Mask

/-! The band estimate controls the true finite-table screening error.
The observation is first restricted without changing coordinates, then
recentered using the similarity law of the separated correlations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Mixing
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {K : CorrelationKernel} {B : ℝ}

/-- Fixed cell, fixed mask and fixed signed model. The free-volume
limit precedes the shrinking-mesh limit. -/
def Report.BandBudget (e : G.Report) (c : G.CellIndex) (S : Finset G.CellIndex)
    (j : Fin 3) (B : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ᶠ r : ℕ in atTop,
    (∫ g, bandCost (QFTModel.Ising3D.box r) (G.bandOrigin n c j) (G.bandWidth n c) (5 * G.bandWidth n c) g
      ∂Gibbs.arrayFieldLaw (boxArray (QFTModel.Ising3D.box r) (e.site n j))
        (boxArray (QFTModel.Ising3D.box r) (e.maskedSite n S 0))) ≤ B

namespace ChartBounds

variable (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

def restrictedLog (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) (j : Fin 3)
    (x : (hg.jointReport F).Sample n) : ℝ :=
  Real.log (hg.restrictedDensity n c j
    (hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x)))

/-- Switching a single grid cell and restricting the report to its
window commute up to the first-moment budget for the separating band. -/
theorem restricted_change (hM : 512 ≤ s.M)
    (c : G.CellIndex) (S : Finset G.CellIndex) (j : Fin 3)
    (hb : (hg.jointReport F).BandBudget c S j B) :
    LimAbsMoment atTop (hg.jointReport F).sampleMeasure (fun n x =>
      let e := hg.jointReport F
      (Real.log (e.density n j (e.maskedInput n (insert c S) 0 x)) -
        Real.log (e.density n j (e.maskedInput n S 0 x))) -
      (hg.restrictedLog F n c (insert c S) j x - hg.restrictedLog F n c S j x)) B := by
  let e := hg.jointReport F
  intro C hc
  filter_upwards [G.eventually_bandScale c hM, hb] with n hs hn
  have hd : G.bandWidth n c < 5 * G.bandWidth n c := by
    have := hs.width_pos
    omega
  obtain ⟨hi, hle⟩ := integral_maskError_le (e.stable n S) (e.stable n (insert c S))
    (hg.joint_window F n c) (e.site n 0) (hg.localReadout F n c) ν hd
    ((gridMask G.N G.M G.K).region_insert S c)
    (e.orthogonal n j) (hg.restrictedSite_orthogonal n c j)
    (hg.inner_localReadout F n c j) (e.boxArray_cell_zero hg hs j)
    (fun D i h => e.boxArray_window_zero hg hs j D i h.le) hn
  exact ⟨hi, hle.trans hc.le⟩

/-- Local recentering is negligible for either mask. Thus the same
band constant applies to the actual local chart in the table. -/
theorem screening_of_band (hM : 512 ≤ s.M) (hK : RepresentsSeparatedMoments μ K)
    (hs : SimilarityCovariant Δ K) (j : Fin 3)
    (hb : ∀ c : G.CellIndex, c.val ∉ frozen G.N G.M G.K → ∀ S : Finset G.CellIndex,
      (hg.jointReport F).BandBudget c S j (B * s.M ^ (-(s.j : ℝ)))) :
    MaskedLog.Screening s atTop (hg.jointReport F).sampleMeasure (hg.logs F)
      (timeParameter (signedStep s.h j)) B := by
  intro c hc S _
  have he : gridParameter G.N c (timeParameter (signedStep s.h j)) =
      G.chartWidth c • G.chartParameter c j.castSucc.castSucc := by
    rw [G.chartParameter_global]
    rfl
  simp only [MaskedLog.screeningError, MaskedContrast.change, ← Mask.region_insert, he,
    hg.logs_chart F, hg.exactMaskModel F j]
  exact LimAbsMoment.replace_increment
    (U := fun n x => Real.log ((hg.jointReport F).density n j
      ((hg.jointReport F).maskedInput n S 0 x)))
    (V := fun n x => Real.log ((hg.jointReport F).density n j
      ((hg.jointReport F).maskedInput n (insert c S) 0 x)))
    (u := fun n => hg.restrictedLog F n c S j)
    (v := fun n => hg.restrictedLog F n c (insert c S) j)
    (hg.restricted_change F hM c S j (hb c hc S))
    (hg.local_log_zero F hK hs c S j)
    (hg.local_log_zero F hK hs c (insert c S) j)

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
