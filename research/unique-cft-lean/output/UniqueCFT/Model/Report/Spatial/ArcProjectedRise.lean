module

public import UniqueCFT.Model.Report.Spatial.ArcWardRow
public import UniqueCFT.Model.Report.Spatial.ArcRealEstimate
public import UniqueCFT.Model.Report.Spatial.ArcProjectedSplit
public import UniqueCFT.Model.Report.Profile.PhysicalFlux
public import UniqueCFT.Lattice.Report.Arc.LowerCommutator

/-! Assemble the actual row differentiation for a scalar tangent
density. Apply the commutator at the same radius as each local
inserted mark before taking the two finite differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc Filter
open _root_.UniqueCFT.Radial (scalarLevel level)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (Config Grid site radialCut separation)
open Rigidity.Ward (generator Flux annulus Contact Split)
open scoped Classical TensorProduct Topology

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000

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
    (hu : L.state.PosteriorUnique)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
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
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hΛ : L.ArcLaw b z Λ) (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    {V : Local B P.menu.A}

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀
local notation "K₀" => Profile.markedKernel ι Λ F.pairSection F.pairTransfer n
local notation "π₁" => δ.projectTensor H₀

variable (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hcube : ∀ d, V = (Cube.action.reading L.action.act d).baseChange B V)
    (hzero : ℓ V = 0)

include hu hz hf hM hC hΛ hℓ hV hflip hcube hzero

theorem arc_projected_rise (hsep : ∀ u, δ.project u = 0 → δ.dot u = 0 → u = 0)
    (hlow : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nontrivial κ],
      Profile.WardFor (Real.log n) b.order G.scalarStep
        (Profile.markedKernel κ ℓ G.pairSection G.pairTransfer n))
    (hcomm : Arc.Posterior.Commutes (H := H₀) δ
      ((levelProject hμ hcf B 3).comp (G.marker 3).L) F.pairSection
      F.pairTransfer.toLinearMap V C.ratio)
    (hframe : ∀ d i j : ℕ, ∀ u : X₀,
      Tendsto (fun k : ℕ =>
        let Z := Far.interior δ F.pairSection ((F.pairScale^(k+i+j)) u) V
          (taper C.ratio (k/(d+1)+i) 0)
        ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j)) (Profile.Frame.output G 3 Z) -
        ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
          (scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L Z)))) atTop (𝓝 0)) :
    Profile.WardFor (Real.log n) b.order F.scalarStep K₀ := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedGroup B
  let _ := inducedSpace B
  let _ := inducedComplete B
  let _ := inducedGroup X₀
  let _ := inducedSpace X₀
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  let _ := inducedComplete Y₀
  let _ := inducedComplete X₀
  have h₀ := L.arc_density_lower hμ hcf hL hr b c δ z hz hf G hV hflip hcube hℓ hzero
  have hz' := L.projected_origin b c δ.project z hz
  have hex := L.physical_expansion hμ hcf hL hr c _ hz' G hℓ V hflip hcube
  refine L.arc_ward_row (ι := ι) hμ hcf hL hr hu b c δ z hz hf F G hM hC
    hΛ hℓ hV hflip hcube hsep hlow hex ?_
  intro _ _ _ _ _ _ _ _ _ _ S hS
  obtain ⟨Γ,hp,hQ,hm⟩ :=
    L.arc_real_leg_of_commutator hμ hcf hL hr b c δ z hz F G hM hC h₀ hcomm S hS
  refine ⟨δ.dotTensor H₀ + Γ.comp π₁,hp,hQ,fun v m y hy l => ?_⟩
  exact L.arc_projected_split hu hμ hcf hL hr b c δ z hz hf F G hM hC hℓ hΛ hV hflip hcube hzero
    v l m y hy hframe Γ hm

end UniqueCFT.Report.Radial.CubeChart
end
