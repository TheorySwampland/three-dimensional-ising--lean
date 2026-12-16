module

public import UniqueCFT.Model.Report.Null.ArcGap
public import UniqueCFT.Model.Report.Profile.Higher

/-! The two annular estimates for a deformed energy-three marker.
All spectral input comes from the actual family of radial levels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {ℓ : Arc.Local A P.menu.A →ₗ[A] A}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

theorem LevelFamily.spatial
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (G : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hneg : (Cube.action.relabel G.act Cube.negative).SymmetricRing w q)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
        P.menu.flip (G.act Cube.negative) ℓ)
    (v : A ⊗[ℝ] ↥(level hcf.1 3)) :
    Arc.SpatialBound (H := ↥(level hcf.1 3)) n (F.marker 3).L ((F.marker 3).M v)
      ℓ P.menu.flip (G.act Cube.negative) :=
  (F.spectrum hq hc).spatial (H := ↥(level hcf.1 3)) (L := (F.marker 3).L)
    (F.continuous 3) (F.annihilates 3) hc hn
    (F.arc_gap hq hc ho G hspin hneg hℓ)
    (Profile.higher F hq hc (Arc.report_matches _ _ _) ho v)

end UniqueCFT.Report.Null
end
