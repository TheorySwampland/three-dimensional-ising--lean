module

public import UniqueCFT.Model.Report.Profile.FrameSection
public import UniqueCFT.Model.Report.Null.PairAverage
public import UniqueCFT.Lattice.Report.Spatial.CubeAverage

/-! The real spin and cubic average represents the original marked
section in the formal quotient. -/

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
    {q : A ⊗[ℝ] Space P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu) (ho : Odd n) (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report b D q))

include ho hp hs' hg S in
theorem pairAverage_sub (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    F.pairAverage G y - F.pairSection y ∈ Resampling.extended b w a q := by
  rw [pairAverage,LinearMap.comp_apply]
  refine G.tableAverage_sub _ _ (fun g z hz => (hg g).preserves hp b z hz)
    (fun i => ?_) (fun i j hij => ?_) ?_
  · exact F.pairSection_generator G ho hp hs' hg S (.single i) y
  · exact F.pairSection_generator G ho hp hs' hg S (.exchange i j hij) y
  rw [← Relabel.spin_reading P.menu.flip P.menu.involutive]
  exact F.pairSection_generator G ho hp hs' hg S .parity y

end UniqueCFT.Report.Null.LevelFamily
end
