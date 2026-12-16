module

public import UniqueCFT.Model.Report.Null.PairFourth
public import UniqueCFT.Model.Report.Null.PairAverageSub

/-! Spatial bounds for the original scalar mark and the invariant
representative, obtained from the same deformed physical chart. -/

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

variable (hq : Resampling.realPart b q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (G : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hcube : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ)

include F hq hc ho G hspin hcube hℓ

theorem pair_fourth (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Arc.Far.Fourth ℓ (F.pairSection v) := by
  have hu : Resampling.realPart b q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hT := Arc.Posterior.solved_report D hu hc.compatible ho
  exact (F.pair_fourth_of_sub hq hc ho G hspin hℓ v
    (F.pairAverage_sub G ho hc hspin hcube hT v)).2

theorem pairAverage_fourth (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Arc.Far.Fourth ℓ (F.pairAverage G v) := by
  have hu : Resampling.realPart b q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hT := Arc.Posterior.solved_report D hu hc.compatible ho
  exact (F.pair_fourth_of_sub hq hc ho G hspin hℓ v
    (F.pairAverage_sub G ho hc hspin hcube hT v)).1

end UniqueCFT.Report.Null.LevelFamily
end
