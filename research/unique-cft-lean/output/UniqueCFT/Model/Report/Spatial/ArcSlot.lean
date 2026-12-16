module

public import UniqueCFT.Model.Report.Spatial.ArcMany
public import UniqueCFT.Model.Report.Spatial.ArcTransport
public import UniqueCFT.Model.Report.Profile.InnerPrimary
public import UniqueCFT.Model.Report.Profile.ScalarKernel
public import UniqueCFT.Model.Report.Null.InnerLegs
public import UniqueCFT.Analysis.Rigidity.Ward.InnerOffset

/-! Insert the scalar component of the physical interior into
the lower-order many-point function. The slot is evaluated before
taking the limit, with the two integer offsets left independent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc Filter
open _root_.UniqueCFT.Radial (level scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Ward (annulus gapLevel logRadius)
open Rigidity.Profile (Config separation)
open Profile (innerEval realCoupling realTable innerLevel Frame)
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
    (c : Base B) (δ : Differential A B) (z : B ⊗[ℝ] L.germ.Base)
    (hz : coefficient c.residue.toLinearMap z = 0)
    {b : Base A} {z₀ : A ⊗[ℝ] L.germ.Base}
    (F : L.ArcFamily hμ hcf hL hr b z₀)
    (G : L.ArcFamily hμ hcf hL hr c z)
    {ℓ : Local B P.menu.A →ₗ[B] B} (hℓ : L.ArcLaw c z ℓ) (V : Local B P.menu.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀

include hz hℓ in
theorem arc_slot (v : ι → X₀) (l : B →ₗ[ℝ] ℝ) (X : Config ι)
    (hx : X ∈ (separation ι).region) :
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
    ∀ Γ : Y₀ →L[ℝ] Y₀,
      let Q := δ.dotTensor H₀ + Γ.comp p
      (∀ d i j : ℕ, ∀ u : X₀, Tendsto (fun k : ℕ =>
        let m := k+i+j
        let r := k/(d+1)+i
        (G.pairTransfer.toLinearMap ^ m)
          (M (Far.interior δ F.pairSection ((F.pairScale^m) u) V (taper C.ratio r 0))) -
          (Q u + J (r*τ-m*τ) (p u))) atTop (𝓝 0)) →
      ∀ (s : ι) (d i j : ℕ), Tendsto (fun k : ℕ =>
        let m := k+i+j
        let r := k/(d+1)+i
        innerEval (LevelFamily.projectedFrame hμ hcf δ v) s 3
          (Rigidity.Profile.kernel n (realCoupling G (innerLevel s 3))
            (realTable G ℓ l (innerLevel s 3)) X)
          (((Frame.transfer G 3).toContinuousLinearMap ^ m) (scalarFrame hμ hcf B
            (M (Far.interior δ F.pairSection ((F.pairScale^m) (v s)) V (taper C.ratio r 0))))) -
          l (K X (Rigidity.Ward.insert p
            (Q + (J (logRadius (n:ℝ)⁻¹ (gapLevel d k+j))).comp p) v s))) atTop (𝓝 0) := by
  let _ := inducedGroup X₀
  let _ := inducedSpace X₀
  let _ := inducedComplete X₀
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  let _ := inducedComplete Y₀
  let _ := inducedGroup B
  let _ := inducedSpace B
  dsimp only
  intro Γ hΓ s d i j
  let π := δ.projectTensor H₀
  let Q := δ.dotTensor H₀ + Γ.comp π
  let J := annulus Rigidity.Profile.radialCut (Profile.scalarKernel G V)
  let M := (levelProject hμ hcf B 3).comp (G.marker 3).L
  let y (k : ℕ) := M (Far.interior δ F.pairSection ((F.pairScale^(k+i+j)) (v s))
    V (taper C.ratio (k/(d+1)+i) 0))
  have hs := L.arc_joint hμ hcf hL hr c z hz G hℓ X hx
  have ht := hs.toSlots.insert_error l π Q J v s n d i j
    (a := fun k => (G.pairTransfer.toLinearMap^(k+i+j)) (y k)) (hΓ d i j (v s))
  have hK := L.arc_many hμ hcf hL hr c z hz G hℓ X hx
  obtain ⟨_,hp,hspin,hg⟩ := L.arc_admissible c z
  refine ht.congr fun k => congrArg (· - _) ?_
  exact (Profile.inner_primary G L.action (L.arc_code c z hz) hp L.spectral.odd hspin hg
    hℓ l hx hK (π ∘ v) s (k+i+j) (y k)).symm

end UniqueCFT.Report.Radial.CubeChart
end
