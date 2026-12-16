module

public import UniqueCFT.Model.Report.Spatial.ArcLegEstimate
public import UniqueCFT.Model.Report.Null.PairOrder

/-! Transfer the one-leg estimate to the real endomorphisms of
the scalar levels used in the Ward identity. -/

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
    (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    (hM : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(Null.localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (hC : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    {V : Arc.Local B P.menu.A}
    (hlow : ∀ d < 3, (G.marker d).L V = 0)

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀

include hz hM hC hlow

theorem arc_real_leg_of_commutator
    (hcomm :
      let step := δ.lowerMap (H := H₀) (E := H₀) F.pairTransfer.toLinearMap
      let P := fun j => Arc.connection (H := H₀) δ
        ((levelProject hμ hcf B 3).comp (G.marker 3).L) F.pairSection V (Arc.taper C.ratio j 0)
      ∀ (y : Y₀) (l : Y₀ →ₗ[ℝ] ℝ),
        Tendsto (fun j => l ((step * P (j+1) - P j * step) y)) atTop
          (𝓝 (l (δ.dotMap (H := H₀) (E := H₀) F.pairTransfer.toLinearMap y)))) :
    let _ := inducedGroup X₀
    let _ := inducedSpace X₀
    let _ := inducedComplete X₀
    let _ := inducedGroup Y₀
    let _ := inducedSpace Y₀
    let _ := inducedComplete Y₀
    let τ := Real.log n
    let X := generator τ b.order (F.scalarStep.restrictScalars ℝ).toContinuousLinearMap
    let Z := generator τ b.order (G.scalarStep.restrictScalars ℝ).toContinuousLinearMap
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
  let _ := inducedGroup X₀
  let _ := inducedSpace X₀
  let _ := inducedComplete X₀
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  let _ := inducedComplete Y₀
  let law := fun (Xstep : X₀ →L[ℝ] X₀) (Ystep : Y₀ →L[ℝ] Y₀) =>
      let τ := Real.log n
      let X := generator τ b.order Xstep
      let Z := generator τ b.order Ystep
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
              (Q u + J (l*τ-m*τ) (p u))) atTop (𝓝 0)
  exact (congrArg₂ law F.markedStep_eq G.markedStep_eq).mp
    (L.arc_leg_of_commutator hμ hcf hL hr b c δ z hz F G hM hC hlow hcomm)

end UniqueCFT.Report.Radial.CubeChart
end
