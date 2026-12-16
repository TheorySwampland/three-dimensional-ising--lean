module

public import UniqueCFT.Conformal.Deformation.PathProfile

/-! Common enlarged finite-dimensional report spaces for all stages on
a given path. The endpoints are exactly the prescribed physical signals
in the original space. The microscopic sampler stays fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling Deformation

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)
    {k : ℕ}

/-- Global deformation from i to j in the original physical units. -/
def fullPath (hk : 8 ≤ k) (hs : s.N * s.L * s.h < refinementThreshold k)
    (i j : Fin 3) : SpatialPath volume G.sites where
  count := patchOffset (G.fullSize k) (G.K + 1)
  profile t n y := patchProfile ν p Δ (G.sampler n) G.dose 0
    (timeParameter (signedStep s.h i)) (timeParameter (signedStep s.h j)) (G.fullStage k t) y.val
  mem t n y := by
    apply patchProfile_memLp le_rfl G.compactDose (stage_contDiff _ _ _ _ _).continuous.measurable
      (G.fullStage_regular hk hs (timeParameter_bound s i) (timeParameter_bound s j) t)
    exact Eventually.of_forall fun _ hx => (G.dose_radius hx).trans (by linarith [s.L_pos])

theorem fullPath_connects (hk : 8 ≤ k) (hs : s.N * s.L * s.h < refinementThreshold k)
    (i j : Fin 3) (e : G.Report) :
    ((G.fullPath hk hs i j).path e.family).Connects
      (fun n => e.signal n i) (fun n => e.signal n j)
      (patchOffset (G.fullSize k) (G.K + 1)) := by
  apply (G.fullPath hk hs i j).connects e.family (fun n => e.site n i) (fun n => e.site n j)
  · intro n y
    have he : G.fullStage k 0 = 0 := funext (stage_zero _ _ _ _)
    have ha := e.signalVectors n i y
    rw [siteProfile_eq_patchProfile ν p (G.sampler n) G.dose Δ (signedStep s.h i) y.val
      (timeParameter (signedStep s.h j)), ← he] at ha
    exact ha
  · intro n y
    have ha := e.signalVectors n j y
    rw [siteProfile_eq_patchProfile ν p (G.sampler n) G.dose Δ (signedStep s.h j) y.val
      (timeParameter (signedStep s.h i))] at ha
    refine ha.trans (Eventually.of_forall fun x => ?_)
    exact (patchProfile_last (φ := G.fullStage k (patchOffset (G.fullSize k) (G.K + 1)))
      (x := x) (dose := G.dose) (fun hx => G.fullStage_end hk
        (by by_contra hn; exact hx (layerDose_zero G.N Δ hn))) y.val).symm

namespace ChartBounds

variable {G} (hg : G.ChartBounds)

/-- The original local observation family after adjoining all masks
and the one reflected copy. -/
abbrev chartFamily (c : G.CellIndex) (n : ℕ) :=
  mirrorFamily (M := G.M) 0 c (hg.localFamily n c)

/-- The path is evaluated only on the physical chart window. No
extension of the spin signal beyond that window is implicit here. -/
def chartPath (hk : 8 ≤ k) (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (c : G.CellIndex) (i j : Fin 5) : SpatialPath (volume.restrict (G.chartWindow c)) G.sites where
  count := G.chartSize k
  profile t n y := patchProfile ν p Δ (G.sampler n) G.dose (G.centerAt c)
    (G.chartParameter c i) (G.chartParameter c j) (G.chartStage k c t) y.val
  mem t n y := by
    apply patchProfile_memLp Measure.restrict_le_self G.compactDose
      (stage_contDiff _ _ _ _ _).continuous.measurable (hg.chartStage_regular hk hs c i j t)
    filter_upwards [ae_restrict_mem (measurableSet_cellWindow G.N G.M c)] with x hx
    exact fun _ => (G.chartWindow_radius c hx).trans (by linarith [G.chartScale_pos c])

theorem chartPath_connects (hk : 8 ≤ k) (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (c : G.CellIndex) (i j : Fin 5) :
    ((hg.chartPath hk hs c i j).path (hg.chartFamily c)).Connects
      (fun n => hg.localSignal n c i) (fun n => hg.localSignal n c j) (G.chartSize k) := by
  apply (hg.chartPath hk hs c i j).connects (hg.chartFamily c)
    (fun n => hg.localSite n c i) (fun n => hg.localSite n c j)
  · intro n y
    have he : G.chartStage k c 0 = 0 := funext (stage_zero _ _ _ _)
    have ha := hg.localSite_ae n c i y
    rw [G.chartSiteProfile_eq_patchProfile n c i y (G.chartParameter c j), ← he] at ha
    exact ha
  · intro n y
    have ha := hg.localSite_ae n c j y
    rw [G.chartSiteProfile_eq_patchProfile n c j y (G.chartParameter c i)] at ha
    apply ha.trans
    filter_upwards [ae_restrict_mem (measurableSet_cellWindow G.N G.M c)] with x hx
    exact (patchProfile_last (φ := G.chartStage k c (G.chartSize k))
      (x := x) (dose := G.dose) (fun _ => G.chartStage_end hk c hx) y.val).symm

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
