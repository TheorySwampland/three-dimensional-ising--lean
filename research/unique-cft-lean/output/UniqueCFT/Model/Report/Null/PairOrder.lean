module

public import UniqueCFT.Model.Report.Null.PairLeg
public import UniqueCFT.Analysis.Rigidity.Ward.GeneratorOrder
public import UniqueCFT.Lattice.Report.Arc.MarkedNil

/-! The real continuous step in the Ward equation is the normalized
pair transfer. On a projected family, using either available order
of nilpotence gives the same logarithmic generator. -/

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


open Rigidity.Arc (inducedGroup inducedSpace)
open Rigidity.Ward (generator generator_order)
open Arc (Mark markedStep)

local notation "H₀" => (scalarLevel hμ hcf)

theorem markedStep_eq :
    let _ := inducedGroup (Mark A H₀)
    let _ := inducedSpace (Mark A H₀)
    markedStep (H := H₀) n F.pairTransfer.toLinearMap =
      (F.scalarStep.restrictScalars ℝ).toContinuousLinearMap := by
  let _ := inducedGroup (Mark A H₀)
  let _ := inducedSpace (Mark A H₀)
  apply ContinuousLinearMap.ext
  intro x
  change (n:ℝ)^3 • F.pairTransfer x = (n:A)^3 • F.pairTransfer x
  rw [← algebraMap_smul A,map_pow,map_natCast]

theorem markedStep_nilpotent :
    let _ := inducedGroup (Mark A H₀)
    let _ := inducedSpace (Mark A H₀)
    (markedStep (H := H₀) n F.pairTransfer.toLinearMap - 1)^b.order = 0 := by
  let _ := inducedGroup (Mark A H₀)
  let _ := inducedSpace (Mark A H₀)
  let U := (F.scalarStep.restrictScalars ℝ).toContinuousLinearMap
  have hp (k : ℕ) (x : Mark A H₀) : ((U-1)^k) x = ((F.scalarStep-1)^k) x := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  dsimp only
  rw [F.markedStep_eq]
  apply ContinuousLinearMap.ext
  intro x
  exact (hp b.order x).trans (by rw [F.scalarStep_nilpotent,LinearMap.zero_apply,zero_apply])

theorem marked_order
    (hc : d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C) :
    let _ := inducedGroup (Mark B H₀)
    let _ := inducedSpace (Mark B H₀)
    generator (Real.log n) b.order (markedStep (H := H₀) n G.pairTransfer.toLinearMap) =
      generator (Real.log n) c.order (markedStep (H := H₀) n G.pairTransfer.toLinearMap) := by
  let _ := inducedGroup (Mark B H₀)
  let _ := inducedSpace (Mark B H₀)
  have hp : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
  have hv := (d.marked_exp_nil (H := H₀) b F.pairTransfer.toLinearMap hp F.pairTransfer_small).2
  rw [F.pairTransfer_lower d G hc] at hv
  exact generator_order (Real.log n) hv G.markedStep_nilpotent

end UniqueCFT.Report.Null.LevelFamily
end
