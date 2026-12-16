module

public import UniqueCFT.Model.Report.Profile.Calibration
public import UniqueCFT.Model.Report.Spatial.ArcTransport
public import UniqueCFT.Model.Report.Spatial.ArcFamily

/-! The calibrated scalar connection along an actual finite-ring
point of the center chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Lift
open _root_.UniqueCFT.Radial (scalarLevel level)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete inducedOperator)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Arc.Differential A B) (z : A ⊗[ℝ] L.germ.Base)

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)

theorem arc_calibration (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    (hM : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(Null.localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (V : Arc.Local B P.menu.A) (hv : ∀ e < 3, (G.marker e).L V = 0) :
    let _ := inducedGroup W
    let _ := inducedSpace W
    let _ := inducedComplete W
    let M := (levelProject hμ hcf B 3).comp (G.marker 3).L
    let Q := fun j => Arc.connection δ M F.pairSection V (Arc.taper C.ratio j 0)
    let Qr := fun j => inducedOperator (E := W) (F := W) ((Q j).restrictScalars ℝ)
    ∃ Γ : W →L[ℝ] W, ∃ d A₁ A₂ : ℝ, 0 < d ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ ∀ j : ℕ, 1 ≤ j →
      ‖Qr j - Rigidity.Ward.annulus Rigidity.Profile.radialCut
        (Profile.scalarKernel G V) (j*Real.log n) - Γ‖ ≤
        A₁/(Real.exp (j*Real.log n))^d + A₂*(Real.exp (j*Real.log n))^(-1/2:ℝ) := by
  let z₀ := δ.project.toLinearMap.rTensor _ z
  have hz₀ := L.projected_origin b c δ.project z hz
  exact Profile.critical_calibration G (L.arc_code c z₀ hz₀) (L.arc_admissible c z₀).2.1
    (L.arc_matches c z₀) L.spectral.odd δ F V hv hM

end UniqueCFT.Report.Radial.CubeChart
end
