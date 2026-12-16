module

public import UniqueCFT.Model.Report.Profile.Ward
public import UniqueCFT.Model.Report.Profile.ScalarSample

/-! The finite marked connection, in scalar coordinates, has a
single contact constant and an annular flux. The remainder has two
strict power margins in the lattice radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete inducedOperator)
open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (output)
open scoped Classical TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {b : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    {c : Base B} {q' : B ⊗[ℝ] Space P.menu.A} {T' : Arc.Reading c n P.menu.A}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q' T')

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)

theorem critical_calibration (hq : Resampling.realPart c q' = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q') (ht : T'.Matches D q') (ho : Odd n)
    (δ : Arc.Differential A B)
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    (V : Arc.Local B P.menu.A) (hv : ∀ e < 3, (G.marker e).L V = 0)
    (hM : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    let _ := inducedComplete W
    let L := (levelProject hμ hcf B 3).comp (G.marker 3).L
    let Q := fun j => Arc.connection δ L F.pairSection V (Arc.taper hn j 0)
    let Qr := fun j => inducedOperator (E := W) (F := W) ((Q j).restrictScalars ℝ)
    ∃ Γ : W →L[ℝ] W, ∃ d M N : ℝ, 0 < d ∧ 0 ≤ M ∧ 0 ≤ N ∧ ∀ j : ℕ, 1 ≤ j →
      ‖Qr j - Rigidity.Ward.annulus radialCut (scalarKernel G V) (j*Real.log n) - Γ‖ ≤
        M/(Real.exp (j*Real.log n))^d + N*(Real.exp (j*Real.log n))^(-1/2:ℝ) := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  let _ := inducedComplete W
  exact calibration_of_sample G hq hc ht ho δ F V hM
    (critical_ward_projected G hq hc ht ho V hv (scalarIn B hμ hcf)
      (scalarOut B hμ hcf) (scalarSample G V) (scalarSample_apply G V))

end UniqueCFT.Report.Profile
end
