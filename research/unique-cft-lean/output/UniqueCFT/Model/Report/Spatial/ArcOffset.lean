module

public import UniqueCFT.Model.Report.Spatial.ArcSample
public import UniqueCFT.Model.Report.Profile.ChannelLeg
public import UniqueCFT.Lattice.Report.Arc.JetOperator
public import UniqueCFT.Model.Report.Spatial.ArcMany
public import UniqueCFT.Analysis.Rigidity.Ward.OffsetSplit

/-! A single growth exponent works for all insertions in a finite
configuration. Its inner and outer remainders have the two orders of
offsets required in the lattice identification. -/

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
open Rigidity.Ward (annulus Split Offset gapLevel Discard logRadius regulated)
open Profile (markedKernel)

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀


theorem arc_offset (X : Config ι) (hx : X ∈ (separation ι).region) :
    let _ := inducedGroup X₀
    let _ := inducedSpace X₀
    let _ := inducedGroup Y₀
    let _ := inducedSpace Y₀
    let _ := inducedGroup B
    let _ := inducedSpace B
    let p := δ.projectTensor H₀
    let J := annulus radialCut (Profile.scalarKernel G W)
    let K := markedKernel ι ℓ G.pairSection G.pairTransfer n
    let K' := markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n
    ∀ Q : X₀ →L[ℝ] Y₀,
      (∀ a, ∀ᶠ d : ℕ in atTop, Discard (fun k i j =>
        innerValue C.ratio ℓ l δ (fun _ => F.pairSection) (fun _ => F.pairScale)
          v W a id (k+i+j) (k/(d+1)+i) (placeGrid (cell n (k+i+j) X)) -
        l (K X (Rigidity.Ward.insert p
          (Q + (J (logRadius (n:ℝ)⁻¹ (gapLevel d k+j))).comp p) v a)))) →
      (∀ d : ℕ, 0 < d → Discard (fun k j i =>
        let t := k+i+j
        let r := k/(d+1)+i
        let Y := cell n t X
        (∑' u, Rigidity.Profile.exterior radialCut (site n t Y) ((n:ℝ)^r / (n:ℝ)^t) (site n t u) *
          far_sample (outerLegs G (LevelFamily.projectedFrame hμ hcf δ v)) ℓ l W t Y u) -
        l (regulated radialCut (((n:ℝ)⁻¹)^(gapLevel d k+j)) K' (Profile.legMark G W) X
          (p ∘ v)))) →
      Split radialCut (n:ℝ)⁻¹ p Q J K K' (Profile.legMark G W) X v l
        (l (δ.dot (markedKernel ι Λ F.pairSection F.pairTransfer n X v))) := by
  let _ := inducedGroup X₀
  let _ := inducedSpace X₀
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  let _ := inducedGroup B
  let _ := inducedSpace B
  intro _ _ _ _ _ _ p' J K K' Q hi ho
  let inner : ℕ → ι → Offset ℝ := fun d a k i j =>
    innerValue C.ratio ℓ l δ (fun _ => F.pairSection) (fun _ => F.pairScale)
      v W a id (k+i+j) (k/(d+1)+i) (placeGrid (cell n (k+i+j) X))
  let outer : ℕ → Offset ℝ := fun d k i j =>
    let t := k+i+j
    let r := k/(d+1)+i
    let Y := cell n t X
    ∑' z, Rigidity.Profile.exterior radialCut (site n t Y) ((n:ℝ)^r / (n:ℝ)^t) (site n t z) *
      far_sample (outerLegs G (LevelFamily.projectedFrame hμ hcf δ v)) ℓ l W t Y z
  have ht := L.arc_sample_limit hu hμ hcf hL hr b c δ z hz hf F G hM hC hℓ hΛ hW hflip hG hzero
      v l X (L.arc_many hμ hcf hL hr b z hz F hΛ X hx)
  exact Split.of_eventually radialCut (n:ℝ)⁻¹ p' Q J K K' (Profile.legMark G W)
    X v l (l (δ.dot (markedKernel ι Λ F.pairSection F.pairTransfer n X v))) inner outer hi ho ht

end UniqueCFT.Report.Radial.CubeChart
end
