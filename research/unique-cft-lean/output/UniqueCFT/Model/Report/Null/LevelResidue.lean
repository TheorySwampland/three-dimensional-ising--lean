module

public import UniqueCFT.Model.Report.Null.LevelTransfer
public import UniqueCFT.Model.Report.Projection.MarkCenter

/-! The restriction of the physical marking has the real central
reading as residue on the entire invariant plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space BlockMap JetChart)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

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
    {B : BlockMap P n w a D.slot D.parameter} {q₀ : Space P.menu.A}

theorem plane_residue (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    (G : MenuAction Cube.action P.menu) (M : JetChart D B q₀)
    (v : A ⊗[ℝ] ↥(M.plane G)) :
    coefficient b.residue.toLinearMap (F.planeRead G M v) =
      Projection.center hμ hcf hL hr w a (M.includePlane G (coefficient b.residue.toLinearMap v)) := by
  have he := Projection.mark_center hμ hcf M hL hr h hs hk hf hn
    (F.marker 3) ((M.plane G).subtype.baseChange A v)
  rw [coefficient_baseChange] at he
  exact he

end UniqueCFT.Report.Null.LevelFamily
end
