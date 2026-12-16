module

public import UniqueCFT.Model.Report.Null.ArcGap
public import UniqueCFT.Model.Report.Null.ShiftFinite
public import UniqueCFT.Lattice.Report.Arc.Far.MeanSpatial
public import UniqueCFT.Lattice.Report.Arc.Far.MarkedTwo

/-! The vacuum edge estimates for the actual radial family. In both
slots the finite translation tests and the spectral gap are those of
the same physical posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level finite_level)
open Arc.Far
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

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

theorem LevelFamily.spatialMean
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (G : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hneg : (Cube.action.relabel G.act Cube.negative).SymmetricRing w q)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
        P.menu.flip (G.act Cube.negative) ℓ)
    (J : Arc.Local A P.menu.A) :
    Arc.SpatialBound n (Arc.meanToMark ℓ) J ℓ P.menu.flip (G.act Cube.negative) := by
  have hu : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hT := Arc.Posterior.solved_report D hu hc.compatible ho
  have ht := shift_finite hμ hcf h hL hr hq hc (fun e => (F.marker e).L)
    (fun e => (F.marker e).Lbase) F.continuous F.annihilates
  have hm (e : ℝ) (x) :
      Arc.Posterior.reverse w a q (Arc.report B D q) ((F.marker e).M x) -
        (F.marker e).M ((F.marker e).C x) ∈ Resampling.extended B w a q := by
    rw [←F.reverse e,←F.invisible e]
    exact (F.marker e).RM x
  refine (F.spectrum hq hc).spatialMean hℓ P.menu.involutive hc hn
    (fun Z he h₀ => (F.arc_gap hq hc ho G hspin hneg hℓ Z h₀ he).1) ?_ J
  intro l e he d hd x y
  let _ : FiniteDimensional ℝ (level hcf.1 e) := finite_level hμ hcf.1 e
  let _ : FiniteDimensional ℝ (level hcf.1 d) := finite_level hμ hcf.1 d
  exact marked_beyond_two hT hc ho hn hℓ ht l he hd (F.marker e).M (F.marker d).M
    (F.marker e).C (F.marker d).C (F.marker e).Cbase (F.marker d).Cbase (hm e) (hm d) x y

end UniqueCFT.Report.Null
end
