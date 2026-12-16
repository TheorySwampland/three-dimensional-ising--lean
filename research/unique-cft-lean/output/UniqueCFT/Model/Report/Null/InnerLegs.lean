module

public import UniqueCFT.Model.Report.Null.PairProjection
public import UniqueCFT.Model.Report.Null.PairFrame
public import UniqueCFT.Model.Report.Null.InteriorSeries
public import UniqueCFT.Lattice.Report.Profile.PairMap

/-! The projected normalized scalar slots in physical frame coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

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
    {q' : B ⊗[ℝ] Space P.menu.A}
    (d : Arc.Differential A B) (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' (Arc.report c D q'))

open Arc.Far Profile
open Rigidity.Profile (Grid placeGrid)

variable {ι : Type*}
    (hM : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (hC : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    (U : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart c q' = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q') (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q')
    (hg : ∀ g, (Cube.action.relabel U.act g).SymmetricRing w q')
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf))

def pairScale : Module.End ℝ (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :=
  F.pairTransfer.symm.toLinearMap.restrictScalars ℝ

theorem pairScale_power (k : ℕ) (u : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    (F.pairScale ^ k) u = (F.pairTransfer.symm.toLinearMap ^ k) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' F.pairTransfer.symm.toLinearMap,mul_apply_eq_comp,
      mul_apply_eq_comp,ih]
    rfl

def projectedFrame (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (d : Arc.Differential A B) (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    ι → Profile.Frame B hμ hcf 3 :=
  fun i => scalarFrame hμ hcf B (d.project.toLinearMap.rTensor _ (v i))

include hM hC hq hp ho hspin hg in
theorem inner_legs (k : ℕ) (y : ι → Site) :
    legs (fun _ : ι => d.lowerMap F.pairSection)
      (fun i => d.project.toLinearMap.rTensor _ ((F.pairScale ^ k) (v i))) y =
      (fun i => shiftA B P.menu.A (y i) (Frame.input G 3
        (((Frame.transfer G 3).symm.toContinuousLinearMap ^ k)
          (projectedFrame hμ hcf d v i)))) := by
  funext i
  rw [legs,← d.lower_apply,F.pairSection_project d G hM.symm,F.pairScale_power,
    inverse_power_map _ (F.pairTransfer_project d G hC.symm),projectedFrame,
    G.pair_inverse_pow U hq hp ho hspin hg,G.pair_input]

end UniqueCFT.Report.Null.LevelFamily
end
