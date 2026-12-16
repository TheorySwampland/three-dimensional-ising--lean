module

public import UniqueCFT.Model.Report.Spatial.ArcOffset
public import UniqueCFT.Model.Report.Spatial.ArcProjectedInterior
public import UniqueCFT.Model.Report.Spatial.ArcExterior
public import UniqueCFT.Model.Report.Spatial.ArcMany
public import UniqueCFT.Analysis.Rigidity.Ward.GridIdentification

/-! Combine the projected interior and the full exterior on the same
differentiated grid. The interior projection estimate is kept separate
from the single-leg convergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    (hu : L.state.PosteriorUnique)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    (hM : δ.lowerMap (H := ↥(_root_.UniqueCFT.Radial.level hcf.1 3))
      (E := ↥(Null.localized P.menu.A)) (F.marker 3).M = (G.marker 3).M)
    (hC : δ.lowerMap (H := ↥(_root_.UniqueCFT.Radial.level hcf.1 3))
      (E := ↥(_root_.UniqueCFT.Radial.level hcf.1 3)) (F.marker 3).C = (G.marker 3).C)
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    (hΛ : L.ArcLaw b z Λ)
    {W : Local B P.menu.A}
    (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : W = (tableSpin P.menu.flip).baseChange B W)
    (hG : ∀ d, W = (Cube.action.reading L.action.act d).baseChange B W)
    (hzero : ℓ W = 0)

open Arc.Far Filter
open Rigidity.Profile (Grid placeGrid radialCut site Config cell)
open _root_.UniqueCFT.Radial (scalarLevel)
open Profile (outerLegs ManyLimit)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (l : B →ₗ[ℝ] ℝ)

include hu hz hf hM hC hℓ hΛ hW hflip hG hzero

open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (separation)
open Rigidity.Ward (annulus Split Offset)
open Profile (markedKernel)

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀

theorem arc_projected_split (m : ℕ) (y : Grid (ι × Fin 3)) (hx : site n m y ∈ (separation ι).region)
    (hframe : ∀ d i j : ℕ, ∀ u : X₀,
      Tendsto (fun k : ℕ =>
        let Z := Far.interior δ F.pairSection ((F.pairScale^(k+i+j)) u) W
          (taper C.ratio (k/(d+1)+i) 0)
        ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j)) (Profile.Frame.output G 3 Z) -
        ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
          (scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L Z)))) atTop (𝓝 0)) :
    let _ := inducedGroup X₀
    let _ := inducedSpace X₀
    let _ := inducedComplete X₀
    let _ := inducedGroup Y₀
    let _ := inducedSpace Y₀
    let _ := inducedComplete Y₀
    let _ := inducedGroup B
    let _ := inducedSpace B
    let τ := Real.log n
    let p := δ.projectTensor H₀
    let J := annulus radialCut (Profile.scalarKernel G W)
    let T := F.pairTransfer.symm.toLinearMap.restrictScalars ℝ
    let M := (levelProject hμ hcf B 3).comp (G.marker 3).L
    ∀ Γ : Y₀ →L[ℝ] Y₀,
      let Q := δ.dotTensor H₀ + Γ.comp p
      (∀ d i j : ℕ, ∀ u : X₀, Tendsto (fun k : ℕ =>
        let t := k+i+j
        let r := k/(d+1)+i
        (G.pairTransfer.toLinearMap ^ t)
          (M (Far.interior δ F.pairSection ((T^t) u) W (taper C.ratio r 0))) -
          (Q u + J (r*τ-t*τ) (p u))) atTop (𝓝 0)) →
      Split radialCut (n:ℝ)⁻¹ p Q J (markedKernel ι ℓ G.pairSection G.pairTransfer n)
        (markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n)
        (Profile.legMark G W) (site n m y) v l
        (l (δ.dot (markedKernel ι Λ F.pairSection F.pairTransfer n (site n m y) v))) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ Γ Q hΓ
  refine L.arc_offset hu hμ hcf hL hr b c δ z hz hf F G hM hC hℓ hΛ hW hflip hG hzero
    v l (site n m y) hx Q ?_ ?_
  · exact L.arc_interior_projected hμ hcf hL hr b c δ z hz F G hM hC hℓ v l m y hx hframe Γ hΓ
  exact fun _ hd => L.arc_exterior hμ hcf hL hr b c δ z hz hf G hℓ hW hflip hG hzero v l hd hx

end UniqueCFT.Report.Radial.CubeChart
end

