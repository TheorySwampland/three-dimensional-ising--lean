module

public import UniqueCFT.Conformal.ObservationBoundChart
public import UniqueCFT.Observation.MaskMirrorReadout

/-! Identification of the local Gaussian signals with physical lattice
readouts. On ordinary windows the dose is exactly constant, giving the
input and signed chart identities used by the mirror argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

/-- A spin in units of the dose on the layer of c. -/
def localSpin (n : ℕ) (c : G.CellIndex) (σ : SpinConfiguration) (z : Site) : ℝ :=
  (normalization ν p (G.m n : ℝ)⁻¹)⁻¹ * (G.chartWidth c ^ (Δ - 3/2)) * spinValue σ z

theorem dose_window (c : G.CellIndex) (ho : c.val.2 ∈ ordinary G.N G.M c.val.1)
    {x : Point 2} (hx : x ∈ G.chartWindow c) :
    G.dose x = G.chartWidth c ^ (Δ - 3/2) := by
  have hn := locate_near (width_pos G.N_pos c.val.1) hx
  have hl := near_mem_layer ho (hn.mono (show G.M ≤ 5 * G.M by omega))
  exact layerDose_eq G.N Δ (mem_grid.mp c.property).1 ((locate_mem_layer G.N_pos _).mp hl)

namespace ChartBounds

variable {G : AlignedGrid ν p μ Δ f s} (hg : G.ChartBounds)

/-- The whole local signal, allowing the dose to jump at a layer edge. -/
theorem localSignal_ae (n : ℕ) (c : G.CellIndex) (j : Fin 5) (σ : SpinConfiguration) :
    ⇑(hg.localSignal n c j (pattern (G.sites n) σ)).val
      =ᵐ[volume.restrict (G.chartWindow c)] fun x =>
        (normalization ν p (G.m n : ℝ)⁻¹)⁻¹ *
          (G.dose x * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ (-Δ)) *
          spinValue σ ((G.sampler n).site (centeredMap (G.centerAt c) (G.chartParameter c j) x)) := by
  let ρ := pattern (G.sites n) σ
  let L := (hg.localSpace n c).subtypeₗᵢ
  change (L (Signal.linear (hg.localSite n c j) value ρ) : Point 2 → ℝ) =ᵐ[_] _
  simp only [Signal.linear, map_sum, map_smul]
  have hall : ∀ᵐ x ∂volume.restrict (G.chartWindow c), ∀ z : ↥(G.sites n),
      (value z ρ • L (hg.localSite n c j z)) x = value z ρ * G.chartSiteProfile n c j z x := by
    apply ae_all_iff.mpr
    intro z
    filter_upwards [Lp.coeFn_smul (value z ρ) (L (hg.localSite n c j z)),
      hg.localSite_ae n c j z] with x hx hx'
    rw [hx, Pi.smul_apply, smul_eq_mul]
    exact congrArg _ hx'
  have hm : MeasurableSet (G.chartWindow c) := measurableSet_cellWindow _ _ _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun z => value z ρ • L (hg.localSite n c j z)),
    hall, ae_restrict_mem hm] with x hx hz hmem
  let z : ↥(G.sites n) := ⟨_, hg.covers n c j hmem⟩
  rw [hx, Finset.sum_apply, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · rw [hz z, chartSiteProfile,
      ite_eq_left (show (G.sampler n).site (centeredMap (G.centerAt c) (G.chartParameter c j) x)
        = z.val from rfl), mul_one, mul_comm]
    rfl
  · intro y _ hy
    have hn : (G.sampler n).site (centeredMap (G.centerAt c) (G.chartParameter c j) x) ≠ y.val :=
      fun he => hy (Subtype.ext he.symm)
    rw [hz y, chartSiteProfile, ite_eq_right hn, mul_zero, mul_zero]

/-- The reference law restricted to the window agrees with the local
zero-parameter signal for every spin configuration. -/
theorem restrict_signal (e : G.Report) (n : ℕ) (c : G.CellIndex) (σ : SpinConfiguration) :
    ⇑(e.signal n 0 (pattern (G.sites n) σ)).val =ᵐ[volume.restrict (G.chartWindow c)]
      ⇑(hg.localSignal n c 0 (pattern (G.sites n) σ)).val := by
  refine EventuallyEq.trans (ae_restrict_of_ae (e.signal_ae n 0 σ)) ?_
  refine EventuallyEq.trans ?_ (hg.localSignal_ae n c 0 σ).symm
  filter_upwards with x
  simp [spinSignal, signedStep, timeParameter, chartParameter, centeredDenom, centeredMap,
    specialMap, specialDenom, sqLength]

/-- Precisely the spatial chart on ordinary cells. No assumption that the
chosen finite set of sites is closed under reflection occurs here. -/
theorem representsChart (n : ℕ) (c : G.CellIndex)
    (ho : c.val.2 ∈ ordinary G.N G.M c.val.1) (j : Fin 5) :
    RepresentsChart G.N G.M (G.m n) c Δ (G.chartParameter c j) (G.localSpin n c)
      (fun σ => (hg.localSignal n c j (pattern (G.sites n) σ)).val) := by
  intro σ
  have hm : MeasurableSet (G.chartWindow c) := measurableSet_cellWindow _ _ _
  filter_upwards [hg.localSignal_ae n c j σ, ae_restrict_mem hm] with x hx hmem
  rw [hx, G.dose_window c ho hmem]
  unfold chartSignal localSpin
  change _ = centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ (-Δ) *
    ((normalization ν p (G.m n : ℝ)⁻¹)⁻¹ * G.chartWidth c ^ (Δ - 3/2) *
      spinValue σ ((G.sampler n).site (centeredMap (G.centerAt c) (G.chartParameter c j) x)))
  ring

theorem representsInput (n : ℕ) (c : G.CellIndex)
    (ho : c.val.2 ∈ ordinary G.N G.M c.val.1) :
    RepresentsInput G.N G.M (G.m n) c (G.localSpin n c)
      (fun σ => (hg.localSignal n c 0 (pattern (G.sites n) σ)).val) := by
  intro σ
  refine (hg.representsChart n c ho 0 σ).trans ?_
  filter_upwards with x
  simp [chartSignal, chartParameter, centeredDenom, centeredMap, specialMap,
    specialDenom, sqLength]

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
