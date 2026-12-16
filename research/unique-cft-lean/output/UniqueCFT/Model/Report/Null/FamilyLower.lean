module

public import UniqueCFT.Model.Report.Null.JetFamily
public import UniqueCFT.Model.Report.Null.LowerInvisible
public import UniqueCFT.Lattice.Report.Null.Lower
public import UniqueCFT.Lattice.Report.Null.LowerBase
public import UniqueCFT.Lattice.Report.Arc.ProjectLimit
public import UniqueCFT.Lattice.Report.Arc.ReportDot

/-! Functorial lowering of all marked levels of the same posterior.
The operator, section, and readout fields are definitionally the
lowered maps, including when the new ring has extra tangent slots. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem lower_range {A B Y N H : Type} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [Fintype Y] [AddCommGroup N] [Module ℝ N] [AddCommGroup H] [Module ℝ H]
    {b : Base A} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {Z : Mode ℝ ↥(localized Y) N H}
    (Q : System b (Z.scalar A)) (d : Arc.Differential A B) (c : Base B)
    (hc : Resampling.Compatible w a q)
    (he : LinearMap.range Q.σ = Resampling.extended b w a q) :
    LinearMap.range (Q.lower d c).σ =
      Resampling.extended c w a (d.project.toLinearMap.rTensor _ q) :=
  lower_invisible (E := N) b c d w a q hc Q.σ he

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
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {b : Base A} {q : A ⊗[ℝ] Space P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))

def lower (d : Arc.Differential A B) (c : Base B) (hc : Resampling.Compatible w a q)
    (hv : Arc.Posterior.Solved w a q (Arc.report b D q)) :
    LevelFamily hμ hcf h hs hk hf hL hr hn c (d.project.toLinearMap.rTensor _ q)
      (Arc.report c D (d.project.toLinearMap.rTensor _ q)) where
  system t := (F.system t).lower d c
  marker t := (F.marker t).lower d c
  reverse t := by
    change d.lowerMap (F.system t).R = _
    rw [F.reverse,hv.lower_reverse c d,Arc.report_project_eq]
  invisible t := lower_range (Z := realMode hμ hcf h hs hk hf hL hr hn t)
    (F.system t) d c hc (F.invisible t)
  continuous := by
    intro _ t
    exact ScalarRead.lower (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 t)) d (F.continuous t)
  normalized t := Marker.normalized_lower d (m := F.marker t) (F.normalized t)

end UniqueCFT.Report.Null.LevelFamily
end
