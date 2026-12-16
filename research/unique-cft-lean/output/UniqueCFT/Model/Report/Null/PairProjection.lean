module

public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Model.Report.Null.PairLower

/-! Projection of a marked section, its invertible propagation and the
normalized degree-three step. Equalities of the lowered markers are
definitional for a directly lowered family. -/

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

theorem pairSection_project (hm : (G.marker 3).M = d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A)) (F.marker 3).M)
    (x : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    d.project.toLinearMap.rTensor _ (F.pairSection x) =
      G.pairSection (d.project.toLinearMap.rTensor _ x) := by
  refine (d.lower_apply F.pairSection x).trans ?_
  have he := PairMarker.lower_J hμ hcf h hs hk hf hL hr hn (F.marker 3) d
  rw [← hm] at he
  exact LinearMap.congr_fun he _

variable (hc : (G.marker 3).C = d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3)) (F.marker 3).C)

include hc

theorem pairTransfer_project (x : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    d.project.toLinearMap.rTensor _ (F.pairTransfer x) =
      G.pairTransfer (d.project.toLinearMap.rTensor _ x) := by
  refine (d.lower_apply F.pairTransfer.toLinearMap x).trans ?_
  have he := PairMarker.lower_C hμ hcf h hs hk hf hL hr hn (F.marker 3) d
  rw [← hc] at he
  exact LinearMap.congr_fun he _

theorem pairInverse_project (x : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    d.project.toLinearMap.rTensor _ (F.pairTransfer.symm x) =
      G.pairTransfer.symm (d.project.toLinearMap.rTensor _ x) := by
  apply G.pairTransfer.injective
  rw [← F.pairTransfer_project d G hc,F.pairTransfer.apply_symm_apply,
    G.pairTransfer.apply_symm_apply]

theorem scalarStep_project (x : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    d.project.toLinearMap.rTensor _ (F.scalarStep x) =
      G.scalarStep (d.project.toLinearMap.rTensor _ x) := by
  change d.project.toLinearMap.rTensor _ ((n:A)^3 • F.pairTransfer x) =
    (n:B)^3 • G.pairTransfer (d.project.toLinearMap.rTensor _ x)
  rw [d.project_smul,map_pow,map_natCast,F.pairTransfer_project d G hc]

end UniqueCFT.Report.Null.LevelFamily
end
