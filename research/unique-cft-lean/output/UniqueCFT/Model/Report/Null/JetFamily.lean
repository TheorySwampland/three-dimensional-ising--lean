module

public import UniqueCFT.Model.Report.Null.EnergyMarker
public import UniqueCFT.Model.Report.JetCenter

/-! One family of normalized markers across the entire physical
radial spectrum. All levels use the same posterior and have exactly
the same invisible range. The one-point law is proved by the actual
analytic chart at a finite coefficient fixed point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)

set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 800000

structure LevelFamily (B : Base A) (q : A ⊗[ℝ] Space P.menu.A) (T : Arc.Reading B n P.menu.A) where
  system : ∀ d : ℝ, System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A)
  marker : ∀ d : ℝ, Marker (system d)
  reverse : ∀ d, (system d).R = Arc.Posterior.reverse w a q T
  invisible : ∀ d, LinearMap.range (system d).σ = Resampling.extended B w a q
  continuous : let _ := localTopology P.menu.A
               ∀ d, ScalarRead (A := A) (E := ↥(localized P.menu.A))
                 (H := ↥(level hcf.1 d)) (marker d).L
  normalized : ∀ d y,
    (marker d).L (((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).U y) = y

theorem level_family {B : Base A} {q : A ⊗[ℝ] Space P.menu.A}
    {T : Arc.Reading B n P.menu.A} (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hu : Arc.Posterior.CenterLaw w a q q T) :
    Nonempty (LevelFamily hμ hcf h hs hk hf hL hr hn B q T) := by
  choose Q hR he hm using fun d =>
    posterior_marker_energy hμ hcf h hs hk hf hL hr hn d hq hp ht ho hu
  choose m hl hx using hm
  exact ⟨Q,m,hR,he,hl,hx⟩

theorem jet_family {G : Radial.BlockMap P n w a D.slot D.parameter} {u : Space P.menu.A}
    (M : Radial.JetChart D G u) (B : Base A) (q : A ⊗[ℝ] M.E)
    (he : u = encoded P μ K w a) (hq : coefficient B.residue.toLinearMap q = M.x)
    (hc : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q))
    (ho : Odd n) (ht : M.rotate.toLinearMap.baseChange A q = q)
    (hu : Arc.taylorValue B q M.R = q) :
    let y := M.J.toLinearMap.baseChange A q
    Nonempty (LevelFamily hμ hcf h hs hk hf hL hr hn B y (Arc.report B D y)) := by
  have hi : u ∈ D.inputs := he.symm ▸ stationary_input hs hk hf
  have h₀ : Resampling.realPart B (M.J.toLinearMap.baseChange A q) = encoded P μ K w a := by
    rw [Resampling.realPart,coefficient_baseChange,ContinuousLinearMap.coe_coe,hq,M.point,he]
  exact level_family hμ hcf h hs hk hf hL hr hn h₀ hc (Arc.report_matches _ _ _) ho
    (M.cellLaw B q hq hi hc ho ht hu).center

end UniqueCFT.Report.Null
end

