module

public import UniqueCFT.Conformal.ObservationBoundCell
public import UniqueCFT.Conformal.ObservationBoundChart
public import UniqueCFT.Conformal.Deformation.DoseWeight

/-! Concrete global and chart profiles as grid coefficients. Coordinate
changes keep the Jacobian square root separate from the spin scaling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Overlap Deformation
open QFTModel.Ising3D.QuantumFieldTheory
open Tiling (centeredMap centeredDenom)

variable {M r Δ t : ℝ} {D : Finset Site} {ν : CriticalState} {p : NormalizationTest}
    {P : Grid M⁻¹} {u : Point 2 → ℝ} {U : Set (Point 2)}

theorem siteProfile_eq_cellProfile (ν : CriticalState) (p : NormalizationTest)
    (P : Grid M⁻¹) (u : Point 2 → ℝ) (Δ t : ℝ) (i : Site) :
    siteProfile ν p P u Δ t i = cellProfile ν p Δ 1 P
      (fun x => u x * specialDenom (timeParameter t) x ^ (-Δ))
      (specialMap (timeParameter t)) i := by
  funext x
  simp only [siteProfile,cellProfile,Real.one_rpow,one_mul]

theorem siteProfile_support (ν : CriticalState) (p : NormalizationTest) (P : Grid M⁻¹)
    (Δ t : ℝ) (D : Finset Site) (hu : ∀ x, u x ≠ 0 → x ∈ U) :
    CellSupport volume U (specialMap (timeParameter t)) M
      (fun i : ↥D => siteProfile ν p P u Δ t i.val) := by
  have hs := cellProfile_support ν p Δ P (specialMap (timeParameter t)) D
    (μ := volume) (A := fun x => u x * specialDenom (timeParameter t) x ^ (-Δ))
    zero_lt_one (.of_forall fun x hx => hu x (left_ne_zero_of_mul hx))
  simpa only [siteProfile_eq_cellProfile,inv_one,one_smul,one_mul] using hs

theorem SignalVectors.cells {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {v : ↥D → E} (h : SignalVectors ν p P u Δ t L v) :
    CellVectors ν p Δ 1 P (fun x => u x * specialDenom (timeParameter t) x ^ (-Δ))
      (specialMap (timeParameter t)) L v := by
  intro i
  rw [← siteProfile_eq_cellProfile]
  exact h i

namespace AlignedGrid

variable {μ : FieldLaw} {f : RealTest} {s : Scale}
    (G : AlignedGrid ν p μ Δ f s)

theorem chartSiteProfile_eq_cellProfile (n : ℕ) (c : G.CellIndex) (j : Fin 5)
    (i : ↥(G.sites n)) :
    G.chartSiteProfile n c j i = cellProfile ν p Δ 1 (G.sampler n)
      (fun x => G.dose x * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ (-Δ))
      (centeredMap (G.centerAt c) (G.chartParameter c j)) i.val := by
  funext x
  simp only [chartSiteProfile,cellProfile,Real.one_rpow,one_mul]

theorem chartSiteProfile_support (n : ℕ) (c : G.CellIndex) (j : Fin 5) :
    CellSupport (volume.restrict (G.chartWindow c)) (G.chartWindow c)
      (centeredMap (G.centerAt c) (G.chartParameter c j)) (G.m n)
      (G.chartSiteProfile n c j) := by
  have hc : IsCompact (G.chartWindow c) := Tiling.isCompact_window _ _ _
  have hs := cellProfile_support ν p Δ (G.sampler n)
    (centeredMap (G.centerAt c) (G.chartParameter c j)) (G.sites n)
    (μ := volume.restrict (G.chartWindow c))
    (A := fun x => G.dose x * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ (-Δ))
    zero_lt_one ((ae_restrict_mem hc.measurableSet).mono fun _ hx _ => hx)
  simpa only [inv_one,one_smul,one_mul,← G.chartSiteProfile_eq_cellProfile] using hs

theorem ChartBounds.cells {G : AlignedGrid ν p μ Δ f s} (h : G.ChartBounds)
    (n : ℕ) (c : G.CellIndex) (j : Fin 5) :
    CellVectors ν p Δ 1 (G.sampler n)
      (fun x => G.dose x * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ (-Δ))
      (centeredMap (G.centerAt c) (G.chartParameter c j))
      (h.localSpace n c).subtypeₗᵢ (h.localSite n c j) := by
  intro i
  rw [← G.chartSiteProfile_eq_cellProfile]
  exact h.localSite_ae n c j i

end AlignedGrid

/-- Physical profile at one stage of a supported deformation. -/
def patchProfile (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ) (P : Grid M⁻¹)
    (u : Point 2 → ℝ) (z b c : Point 2) (φ : Point 2 → ℝ) (i : Site) (x : Point 2) : ℝ :=
  (normalization ν p M⁻¹)⁻¹ * (u x * patchWeight Δ z b c φ x) *
    if P.site (patchMap z b c φ x) = i then 1 else 0

theorem patchProfile_scaled (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ)
    (P : Grid M⁻¹) (u : Point 2 → ℝ) (z b c x₀ : Point 2) (φ : Point 2 → ℝ)
    (i : Site) (hr : 0 < r) (x : Point 2) :
    r ^ (3/2 : ℝ) * patchProfile ν p Δ P u z b c φ i (x₀ + r • x) =
      cellProfile ν p Δ r P (amplitude r Δ u z b c x₀ φ)
        (fun y => patchMap z b c φ (x₀ + r • y)) i x := by
  rw [patchProfile,cellProfile,amplitude_scale hr]
  ring

theorem siteProfile_eq_patchProfile (ν : CriticalState) (p : NormalizationTest)
    (P : Grid M⁻¹) (u : Point 2 → ℝ) (Δ t : ℝ) (i : Site) (c : Point 2) :
    siteProfile ν p P u Δ t i = patchProfile ν p Δ P u 0 (timeParameter t) c 0 i := by
  funext x
  simp [siteProfile,patchProfile,patchMap,patchWeight,centeredMap,centeredDenom]

theorem AlignedGrid.chartSiteProfile_eq_patchProfile {μ : FieldLaw} {f : RealTest}
    {s : Scale} (G : AlignedGrid ν p μ Δ f s) (n : ℕ) (c : G.CellIndex) (j : Fin 5)
    (i : ↥(G.sites n)) (b : Point 2) :
    G.chartSiteProfile n c j i = patchProfile ν p Δ (G.sampler n)
      G.dose (G.centerAt c) (G.chartParameter c j) b 0 i.val := by
  funext x
  simp [chartSiteProfile,patchProfile,patchMap,patchWeight]

end UniqueCFT.Observation.Spin
end
