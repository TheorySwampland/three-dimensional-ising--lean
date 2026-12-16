module

public import UniqueCFT.Conformal.Deformation.PathGrid
public import UniqueCFT.Conformal.ObservationBoundSignalChart
public import UniqueCFT.Observation.MaskReflection

/-! The true inputs to the three physical paths. A deterministic mask
is absorbed into the dose, while the site sampler and normalization
remain those of the aligned observation grid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

def maskDose (S : Finset G.CellIndex) : Point 2 → ℝ :=
  ((gridMask G.N G.M G.K).region S).indicator G.dose

theorem measurable_maskDose (S : Finset G.CellIndex) : Measurable (G.maskDose S) :=
  G.compactDose.measurable.indicator (measurableSet_gridMask_region G.M S)

theorem maskDose_support (S : Finset G.CellIndex) {x : Point 2}
    (hx : G.maskDose S x ≠ 0) : G.dose x ≠ 0 :=
  fun hz => hx (Set.indicator_apply_eq_zero.mpr fun _ => hz)

theorem shiftInput_covers (j : Fin 3) (n : ℕ) (x : Point 2)
    (_ : x ∈ Set.univ) (hx : G.dose x ≠ 0) :
    (G.sampler n).site (patchMap 0 (timeParameter (signedStep s.h j))
      (timeParameter (signedStep s.h j)) 0 x) ∈ G.sites n := by
  rw [patchMap_zero rfl, centeredMap, sub_zero, zero_add]
  exact G.regular.covers G.compactDose (G.sampler n) _ (G.cover n) j x hx

theorem fullInput_covers (S : Finset G.CellIndex) (n : ℕ) (x : Point 2)
    (hx : x ∈ Set.univ) (hd : G.maskDose S x ≠ 0) :
    (G.sampler n).site (patchMap 0 0 0 0 x) ∈ G.sites n := by
  have he : timeParameter (signedStep s.h 0) = 0 := zero_smul ℝ _
  simpa only [he] using G.shiftInput_covers 0 n x hx (G.maskDose_support S hd)

namespace Report

variable {G} (e : G.Report)

abbrev fullInput (S : Finset G.CellIndex) (n : ℕ) : ↥(G.sites n) → (e.family n).span :=
  (e.stable n S).signal (e.site n 0)

theorem fullInput_linear (S : Finset G.CellIndex) (n : ℕ) :
    Signal.linear (e.fullInput S n) value = (e.stable n S).signal (e.signal n 0) :=
  ((e.stable n S).signal_linear (e.site n 0) value).symm

theorem shiftInput_ae (j : Fin 3) (n : ℕ) (i : ↥(G.sites n)) :
    ⇑(e.site n j i).val =ᵐ[volume] patchProfile ν p Δ (G.sampler n) G.dose 0
      (timeParameter (signedStep s.h j)) (timeParameter (signedStep s.h j)) 0 i.val := by
  rw [← siteProfile_eq_patchProfile]
  exact e.signalVectors n j i

theorem fullInput_ae (S : Finset G.CellIndex) (n : ℕ) (i : ↥(G.sites n)) :
    ⇑(e.fullInput S n i).val =ᵐ[volume]
      patchProfile ν p Δ (G.sampler n) (G.maskDose S) 0 0 0 0 i.val := by
  have he : timeParameter (signedStep s.h 0) = 0 := zero_smul ℝ _
  have hh := siteProfile_eq_patchProfile ν p (G.sampler n) (G.maskDose S) Δ
    (signedStep s.h 0) i.val 0
  rw [he] at hh
  rw [← hh]
  exact ((e.signalVectors n 0).mask (e.stable n S)) i

end Report

namespace ChartBounds

variable {G} (hg : G.ChartBounds)

abbrev chartInput (c : G.CellIndex) (S : Finset G.CellIndex) (n : ℕ) :
    ↥(G.sites n) → (hg.chartFamily c n).span :=
  (hg.local_stable n c S).signal (hg.localSite n c 0)

theorem chartInput_linear (c : G.CellIndex) (S : Finset G.CellIndex) (n : ℕ) :
    Signal.linear (hg.chartInput c S n) value =
      (hg.local_stable n c S).signal (hg.localSignal n c 0) :=
  ((hg.local_stable n c S).signal_linear (hg.localSite n c 0) value).symm

theorem chartInput_ae (c : G.CellIndex) (S : Finset G.CellIndex) (n : ℕ)
    (i : ↥(G.sites n)) :
    ⇑(hg.chartInput c S n i).val =ᵐ[volume.restrict (G.chartWindow c)]
      patchProfile ν p Δ (G.sampler n) (G.maskDose S) (G.centerAt c) 0 0 0 i.val := by
  have he := hg.localSite_ae n c 0 i
  rw [G.chartSiteProfile_eq_patchProfile n c 0 i 0, show G.chartParameter c 0 = 0 from rfl] at he
  rw [chartInput, StableMask.signal_coe]
  filter_upwards [maskProjection_apply (hg.local_stable n c S).measurable
    (hg.localSite n c 0 i).val, he] with x hx hy
  rw [hx]
  by_cases hs : x ∈ (gridMask G.N G.M G.K).region S
  · rw [Set.indicator_of_mem hs, hy]
    simp [patchProfile, maskDose, hs]
  · simp [patchProfile, maskDose, hs]

include hg in
theorem chartInput_covers (c : G.CellIndex) (S : Finset G.CellIndex) (n : ℕ) (x : Point 2)
    (hx : x ∈ G.chartWindow c) (_ : G.maskDose S x ≠ 0) :
    (G.sampler n).site (patchMap (G.centerAt c) 0 0 0 x) ∈ G.sites n := by
  rw [patchMap_zero rfl]
  exact hg.covers n c 0 hx

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
