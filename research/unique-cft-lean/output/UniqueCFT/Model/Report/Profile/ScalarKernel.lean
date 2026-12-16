module

public import UniqueCFT.Model.Report.Profile.Levels
public import UniqueCFT.Model.Report.Null.LevelFixed
public import UniqueCFT.Lattice.Report.Arc.JetOperator

/-! The two marked scalar legs of the level-three kernel in the
coordinate norms used by the one-leg operator identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace)
open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (coord transfer output)
open scoped Classical TensorProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (B : Type) [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)
local notation "E" => Frame B hμ hcf 3

def scalarIn :
    let _ := inducedGroup W
    let _ := inducedSpace W
    W →L[ℝ] E := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  exact ((coord B hμ hcf 3).symm.toLinearMap.comp
    ((levelInclude hμ hcf B 3).restrictScalars ℝ)).toContinuousLinearMap

def scalarOut :
    let _ := inducedGroup W
    let _ := inducedSpace W
    E →L[ℝ] W := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  exact (((levelProject hμ hcf B 3).restrictScalars ℝ).comp
    (coord B hμ hcf 3).toLinearMap).toContinuousLinearMap

theorem scalarIn_apply (x : W) :
    scalarIn B hμ hcf x = (coord B hμ hcf 3).symm (levelInclude hμ hcf B 3 x) := rfl

theorem scalarOut_apply (x : E) :
    scalarOut B hμ hcf x = levelProject hμ hcf B 3 (coord B hμ hcf 3 x) := rfl

variable {B hμ hcf}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {c : Base B} {q : B ⊗[ℝ] Space P.menu.A} {T : Arc.Reading c n P.menu.A}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c q T)

def threeKernel : Rigidity.Profile.Vector → E →L[ℝ] E →L[ℝ] E :=
  Rigidity.Profile.kernel (V := E →L[ℝ] E →L[ℝ] E)
    n (coupling (transfer G 3) (transfer G 3) (transfer G 3)) (levelPair G 3 3 3)

def scalarKernel (V : Arc.Local B P.menu.A) (z : Rigidity.Profile.Vector) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    W →L[ℝ] W := by
  let _ := inducedGroup W
  let _ := inducedSpace W
  exact (scalarOut B hμ hcf).comp (((threeKernel G z).flip (output G 3 V)).comp
    (scalarIn B hμ hcf))

theorem scalarKernel_apply (V : Arc.Local B P.menu.A) (z : Rigidity.Profile.Vector) (x : W) :
    scalarKernel G V z x = scalarOut B hμ hcf
      (threeKernel G z (scalarIn B hμ hcf x) (output G 3 V)) := rfl

end UniqueCFT.Report.Profile
end
