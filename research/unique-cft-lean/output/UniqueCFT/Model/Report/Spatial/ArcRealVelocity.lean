module

public import UniqueCFT.Model.Report.Spatial.ArcVelocity
public import UniqueCFT.Model.Report.Profile.ChannelLeg
public import UniqueCFT.Model.Report.Null.PairOrder
public import UniqueCFT.Model.Report.Spatial.ArcTangent

/-! The projection of a physical density equals the projected
tangent vector and lies in the kernel of the actual Ward generator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc Filter
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Ward (generator)
open scoped Classical TensorProduct Topology

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0) (hf : taylorValue b z L.germ.drift = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    (hM : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(Null.localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (hC : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    {V : Local B P.menu.A}
    (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hv : ScalarDensity ℓ P.menu.flip (L.action.act Cube.negative) V)
    (hlow : ∀ d < 3, (G.marker d).L V = 0)

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀

include hz hV in
theorem arc_leg_mark :
    Profile.legMark G V = G.planeRead L.action L.chart
      (δ.dot.rTensor _ (L.germ.arcPoint b z)) :=
  (L.arc_tangent_mark hμ hcf hL hr b c δ z hz G hV).symm

include hz hf hV in
theorem arc_real_velocity
    (hflip : V = (tableSpin P.menu.flip).baseChange B V) (m : ℕ) :
    let _ := inducedGroup Y₀
    let _ := inducedSpace Y₀
    generator (Real.log n) m (G.scalarStep.restrictScalars ℝ).toContinuousLinearMap
      (Profile.legMark G V) = 0 := by
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  dsimp only
  rw [← G.markedStep_eq]
  exact L.arc_density_velocity hμ hcf hL hr b c δ z hz hf G hV hflip m

end UniqueCFT.Report.Radial.CubeChart
end
