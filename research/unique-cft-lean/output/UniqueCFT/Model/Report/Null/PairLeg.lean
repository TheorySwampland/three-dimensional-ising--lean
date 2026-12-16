module

public import UniqueCFT.Model.Report.Null.PairProjection

/-! The actual degree-three marked modes meet the algebraic
requirements of the one-leg transfer. The same scalar projection
and inclusion are used before and after lowering the jet. -/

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

theorem pairTransfer_small :
    b.Small 1 (F.pairTransfer.toLinearMap -
      algebraMap ℝ A (Real.exp (-Real.log (n:ℝ)*3)) • LinearMap.id) := by
  intro y
  have ht := b.push (levelProject hμ hcf A 3) ((F.marker 3).Cbase (levelInclude hμ hcf A 3 y))
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
    levelProject_include] at ht
  exact ht

theorem pairSection_lower
    (hm : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M) :
    d.lowerMap (H := ↥(scalarLevel hμ hcf)) (E := ↥(localized P.menu.A)) F.pairSection =
      G.pairSection := by
  have he := PairMarker.lower_J hμ hcf h hs hk hf hL hr hn (F.marker 3) d
  rw [hm] at he
  exact he

theorem pairTransfer_lower
    (hc : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C) :
    d.lowerMap (H := ↥(scalarLevel hμ hcf)) (E := ↥(scalarLevel hμ hcf))
      F.pairTransfer.toLinearMap = G.pairTransfer.toLinearMap := by
  have he := PairMarker.lower_C hμ hcf h hs hk hf hL hr hn (F.marker 3) d
  rw [hc] at he
  exact he

theorem pairSection_left
    (hm : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (x : B ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    ((levelProject hμ hcf B 3).comp (G.marker 3).L)
      (d.lowerMap (H := ↥(scalarLevel hμ hcf)) (E := ↥(localized P.menu.A)) F.pairSection x) =
      x := by
  rw [F.pairSection_lower d G hm,LinearMap.comp_apply,G.pairSection_apply,(G.marker 3).LM,
    levelProject_include]

end UniqueCFT.Report.Null.LevelFamily
end
