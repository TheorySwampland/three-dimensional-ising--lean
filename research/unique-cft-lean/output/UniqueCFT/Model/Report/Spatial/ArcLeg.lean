module

public import UniqueCFT.Model.Report.Spatial.ArcCommutator
public import UniqueCFT.Model.Report.Spatial.ArcLegEstimate
public import UniqueCFT.Model.Report.Spatial.ArcBelow
public import UniqueCFT.Model.Report.Null.PairLeg
public import UniqueCFT.Lattice.Report.Arc.LegConvergence

/-! Single-slot insertion for the physical critical level. The
projected derivative, the marked section and the pair kernel all
refer to the same stationary arc, its lower family and its tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc Filter
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Ward (Flux annulus generator)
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

include hz hf hM hC hℓ hV hv hlow

theorem arc_leg :
    let _ := inducedGroup X₀
    let _ := inducedSpace X₀
    let _ := inducedComplete X₀
    let _ := inducedGroup Y₀
    let _ := inducedSpace Y₀
    let _ := inducedComplete Y₀
    let τ := Real.log n
    let X := generator τ b.order (markedStep (H := H₀) n F.pairTransfer.toLinearMap)
    let Z := generator τ b.order (markedStep (H := H₀) n G.pairTransfer.toLinearMap)
    let p := δ.projectTensor H₀
    let J := annulus Rigidity.Profile.radialCut (Profile.scalarKernel G V)
    let T := F.pairTransfer.symm.toLinearMap.restrictScalars ℝ
    let M := (levelProject hμ hcf B 3).comp (G.marker 3).L
    ∀ S : Y₀ →L[ℝ] Y₀, Flux Z J S →
      ∃ Γ : Y₀ →L[ℝ] Y₀,
        let Q := δ.dotTensor H₀ + Γ.comp p
        (∀ x, p (X x) = Z (p x)) ∧
        (∀ x, Q (X x) = Z (Q x) + S (p x)) ∧
        ∀ d i j : ℕ, ∀ u : X₀, Tendsto (fun k : ℕ =>
          let m := k+i+j
          let l := k/(d+1)+i
          (G.pairTransfer.toLinearMap ^ m)
            (M (Far.interior δ F.pairSection ((T^m) u) V (taper C.ratio l 0))) -
            (Q u + J (l*τ-m*τ) (p u))) atTop (𝓝 0) := by
  have h := L.arc_commutator (V := V) (ℓ := ℓ) hμ hcf hL hr b c δ z hz hf F G hM hC hℓ hV hv
  unfold Arc.Posterior.Commutes at h
  exact L.arc_leg_of_commutator (V := V) hμ hcf hL hr b c δ z hz F G hM hC hlow h

end UniqueCFT.Report.Radial.CubeChart
end
