module

public import UniqueCFT.Model.Report.Null.PairAverage
public import UniqueCFT.Model.Report.Null.HighDecay
public import UniqueCFT.Model.Report.Null.VacuumEnergy
public import UniqueCFT.Model.Report.Null.ArcGap
public import UniqueCFT.Lattice.Report.Arc.Far.Fourth

/-! A scalar level-three section and its strictly symmetric
representative have the same fourth-power bound. This uses no
choice of representative in the expectation or the spatial tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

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
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}

theorem pair_fourth_of_sub
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (G : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ)
    (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (hv : F.pairAverage G v - F.pairSection v ∈ Resampling.extended b w a q) :
    Arc.Far.Fourth ℓ (F.pairAverage G v) ∧ Arc.Far.Fourth ℓ (F.pairSection v) := by
  have hs := F.spectrum hq hc
  have ht (d : ℝ) (hd : d < 3) : (F.marker d).L (F.pairAverage G v) = 0 := by
    have hz := (F.marker d).eq_of_invisible (x := F.pairAverage G v) (y := F.pairSection v)
      (by rw [F.invisible]; exact hv)
    rw [hz,F.pairSection_apply,←LinearMap.comp_apply,hs.orthogonal _ _ hd.ne,LinearMap.zero_apply]
  have hu : Arc.ScalarDensity ℓ P.menu.flip (G.act Cube.negative) (F.pairAverage G v) := by
    refine ⟨F.zero_mean hℓ (ht 0 (by norm_num)),F.pairAverage_spin G v,?_⟩
    rw [← Cube.action.relabel_inversion G.act Cube.negative Cube.motion_negative]
    exact F.pairAverage_cube G Cube.negative v
  have hh := F.fourth_energy hq hc ho hspin hℓ hu ht
  exact ⟨hh,hh.congr hℓ hc hv⟩

end UniqueCFT.Report.Null.LevelFamily
end
