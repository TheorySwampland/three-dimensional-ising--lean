module

public import UniqueCFT.Model.Report.Null.PairAverage
public import UniqueCFT.Model.Report.Null.PairLower

/-! The same real averaging endomorphism is used in both coefficient
algebras. Thus the averaged sections project to one another exactly. -/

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
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {c : Base B}
    {q' : B ⊗[ℝ] Space P.menu.A} {T' : Arc.Reading c n P.menu.A}
    (d : Arc.Differential A B) (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' T')
    (M : MenuAction Cube.action P.menu)

theorem pairAverage_lower (hm : (G.marker 3).M =
    d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A)) (F.marker 3).M) :
    d.lowerMap (F.pairAverage M) = G.pairAverage M := by
  have he := PairMarker.lower_J hμ hcf h hs hk hf hL hr hn (F.marker 3) d
  rw [← hm] at he
  have he' : d.lowerMap F.pairSection = G.pairSection := he
  rw [pairAverage,pairAverage,d.lower_comp,lower_baseChange,he']

theorem pairAverage_project (hm : (G.marker 3).M =
    d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A)) (F.marker 3).M)
    (x : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    d.project.toLinearMap.rTensor _ (F.pairAverage M x) =
      G.pairAverage M (d.project.toLinearMap.rTensor _ x) :=
  (d.lower_apply (F.pairAverage M) x).trans (LinearMap.congr_fun (F.pairAverage_lower d G M hm) _)

omit [FiniteDimensional ℝ B] in
theorem pairAverage_dot :
    d.dotMap (F.pairAverage M) = (M.tableAverage.baseChange B).comp (d.dotMap F.pairSection) := by
  simp only [pairAverage,d.dot_comp,lower_baseChange,dot_baseChange,
    LinearMap.zero_comp,zero_add]

end UniqueCFT.Report.Null.LevelFamily
end
