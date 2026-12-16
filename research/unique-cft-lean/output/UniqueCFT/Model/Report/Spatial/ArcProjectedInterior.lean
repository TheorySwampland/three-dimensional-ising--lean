module

public import UniqueCFT.Model.Report.Spatial.ArcSlot
public import UniqueCFT.Model.Report.Null.InnerResonant

/-! Reduce an exact grid interior to its projected scalar slot. The
finite offset polynomial for the other levels is independent of
the convergence rate of that slot. -/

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
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀

include hz hM hC hℓ

theorem arc_interior_projected (v : ι → X₀) (l : B →ₗ[ℝ] ℝ) (m : ℕ) (y : Grid (ι × Fin 3))
    (hx : site n m y ∈ (separation ι).region)
    (hf : ∀ d i j : ℕ, ∀ u : X₀,
      Tendsto (fun k : ℕ =>
        let Z := Far.interior δ F.pairSection ((F.pairScale^(k+i+j)) u) V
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
  let _ := inducedGroup X₀
  let _ := inducedSpace X₀
  let _ := inducedComplete X₀
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  let _ := inducedComplete Y₀
  intro _ _ _ _ _ _ _ π J _ K X Γ Q hΓ s
  let z' := δ.project.toLinearMap.rTensor _ z
  have hz' := L.projected_origin b c δ.project z hz
  obtain ⟨_,hp,hspin,hg⟩ := L.arc_admissible c z'
  let target : ℕ → Rigidity.Ward.Offset ℝ := fun d k _ j =>
    l (K X (Rigidity.Ward.insert π
      (Q + (J (logRadius (n:ℝ)⁻¹ (gapLevel d k+j))).comp π) v s))
  have hs := L.arc_slot hμ hcf hL hr c δ z' hz' F G hℓ V v l X hx Γ hΓ s
  simp only [LinearMap.comp_apply] at hs
  exact F.inner_resonant δ G hM hC L.action (L.arc_code c z' hz') hp L.spectral.odd
    hspin hg v ℓ l V hℓ s X hx (Far.on_grid C.ratio m y) target
    (fun d i j => hf d i j (v s)) hs

end UniqueCFT.Report.Radial.CubeChart
end
