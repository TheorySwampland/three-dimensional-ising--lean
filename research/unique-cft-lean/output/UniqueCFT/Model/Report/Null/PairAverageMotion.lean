module

public import UniqueCFT.Model.Report.Null.PairAverageSub
public import UniqueCFT.Model.Report.Null.PairAverageProjection

/-! The averaged section differs from the marked one by an invisible
vector. Posterior invariance preserves this equivalence after transfer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000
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

theorem reverse_invisible (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T) {f : Arc.Local A P.menu.A}
    (he : f ∈ Resampling.extended b w a q) :
    Arc.Posterior.reverse w a q T f ∈ Resampling.extended b w a q := by
  rw [← F.reverse 3,← F.invisible 3]
  rw [← F.invisible 3] at he
  obtain ⟨z,rfl⟩ := he
  exact (F.system 3).invariant z

theorem pairAverage_motion (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu) (ho : Odd n) (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report b D q)) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Arc.Posterior.reverse w a q (Arc.report b D q) (F.pairAverage G y) -
      F.pairAverage G (F.pairTransfer y) ∈ Resampling.extended b w a q := by
  have hs := F.pairAverage_sub G ho hp hs' hg S
  have hr := F.reverse_invisible (hs y)
  rw [map_sub] at hr
  have he := (Resampling.extended b w a q).sub_mem
    ((Resampling.extended b w a q).add_mem hr (F.pair_motion G ho hp hs' hg S y))
    (hs (F.pairTransfer y))
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at he
  exact he

variable (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu) (ho : Odd n) (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report b D q))

include ho hp hs' hg S

theorem pairAverage_marked (e : ℝ) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    (F.marker e).L (F.pairAverage G y) = (F.marker e).L (F.pairSection y) := by
  apply (F.marker e).eq_of_invisible
  rw [F.invisible]
  exact F.pairAverage_sub G ho hp hs' hg S y

theorem pairAverage_left (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    ((levelProject hμ hcf A 3).comp (F.marker 3).L) (F.pairAverage G y) = y := by
  rw [LinearMap.comp_apply,F.pairAverage_marked G ho hp hs' hg S,
    F.pairSection_apply,(F.marker 3).LM,levelProject_include]

end UniqueCFT.Report.Null.LevelFamily
end
