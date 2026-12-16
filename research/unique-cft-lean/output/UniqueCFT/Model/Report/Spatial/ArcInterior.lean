module

public import UniqueCFT.Model.Report.Spatial.ArcProjectedInterior
public import UniqueCFT.Model.Report.Spatial.ArcInnerFrame

/-! At an exact grid point the whole interior contributes the
differentiated scalar leg. The other energy levels disappear under
the offset averages, and the nonscalar remainder at energy three
vanishes already before averaging. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc Filter
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Ward (annulus gapLevel logRadius Discard)
open Rigidity.Profile (Grid separation site cell placeGrid)
open scoped Classical TensorProduct Topology

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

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
    {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    {V : Local B P.menu.A}
    (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ g, V = (Cube.action.reading L.action.act g).baseChange B V)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀

include hz hM hC hℓ hV hflip hG

theorem arc_interior (v : ι → X₀) (l : B →ₗ[ℝ] ℝ) (m : ℕ) (y : Grid (ι × Fin 3))
    (hx : site n m y ∈ (separation ι).region) :
    let _ := inducedGroup X₀
    let _ := inducedSpace X₀
    let _ := inducedComplete X₀
    let _ := inducedGroup Y₀
    let _ := inducedSpace Y₀
    let _ := inducedComplete Y₀
    let τ := Real.log n
    let p := δ.projectTensor H₀
    let J := annulus Rigidity.Profile.radialCut (Profile.scalarKernel G V)
    let M := (levelProject hμ hcf B 3).comp (G.marker 3).L
    let K := Profile.markedKernel ι ℓ G.pairSection G.pairTransfer n
    let X := site n m y
    ∀ Γ : Y₀ →L[ℝ] Y₀,
      let Q := δ.dotTensor H₀ + Γ.comp p
      (∀ d i j : ℕ, ∀ u : X₀, Tendsto (fun k : ℕ =>
        let a := k+i+j
        let r := k/(d+1)+i
        (G.pairTransfer.toLinearMap ^ a)
          (M (Far.interior δ F.pairSection ((F.pairScale^a) u) V (taper C.ratio r 0))) -
          (Q u + J (r*τ-a*τ) (p u))) atTop (𝓝 0)) →
      ∀ s : ι, ∀ᶠ d : ℕ in atTop, Discard (fun k i j =>
        innerValue C.ratio ℓ l δ (fun _ => F.pairSection) (fun _ => F.pairScale)
          v V s id (k+i+j) (k/(d+1)+i) (placeGrid (cell n (k+i+j) X)) -
        l (K X (Rigidity.Ward.insert p
          (Q + (J (logRadius (n:ℝ)⁻¹ (gapLevel d k+j))).comp p) v s))) := by
  exact L.arc_interior_projected hμ hcf hL hr b c δ z hz F G hM hC hℓ v l m y hx
    (L.arc_inner_frame hμ hcf hL hr b c δ z hz F G hV hflip hG)

end UniqueCFT.Report.Radial.CubeChart
end
