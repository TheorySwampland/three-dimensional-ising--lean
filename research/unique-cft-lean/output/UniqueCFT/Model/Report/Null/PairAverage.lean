module

public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Lattice.Report.Spatial.TableAverage

/-! A strictly invariant representative of the scalar marked section
is obtained by averaging at fixed physical insertion. -/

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
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    (G : MenuAction Cube.action P.menu)

def pairAverage : A ⊗[ℝ] ↥(scalarLevel hμ hcf) →ₗ[A] Arc.Local A P.menu.A :=
  (G.tableAverage.baseChange A).comp F.pairSection

theorem pairAverage_apply (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    F.pairAverage G y = (Fintype.card Cube:ℝ)⁻¹ • ∑ g : Cube,
      (Cube.action.reading G.act g).baseChange A
        (Arc.spinAverage P.menu.flip (F.pairSection y)) := by
  rw [pairAverage,LinearMap.comp_apply,G.tableAverage_base]

theorem pairAverage_spin (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    (tableSpin P.menu.flip).baseChange A (F.pairAverage G y) = F.pairAverage G y := by
  rw [pairAverage,LinearMap.comp_apply,G.tableAverage_base_spin]

theorem pairAverage_cube (g : Cube) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    (Cube.action.reading G.act g).baseChange A (F.pairAverage G y) = F.pairAverage G y := by
  rw [pairAverage,LinearMap.comp_apply,G.tableAverage_base_action]

end UniqueCFT.Report.Null.LevelFamily
end
