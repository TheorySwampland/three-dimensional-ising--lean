module

public import UniqueCFT.Model.Report.Spatial.ArcKernelProject
public import UniqueCFT.Model.Report.Profile.ChannelLeg
public import UniqueCFT.Analysis.Rigidity.Ward.RowAscent
public import UniqueCFT.Lattice.Report.Profile.WardFor
public import UniqueCFT.Lattice.Report.Arc.JetSeparation

/-! The coefficient step for the marked kernels of two actual
stationary families. The input consists of the lower identities,
the local shell estimates, and the split of the differentiated
lattice rows. -/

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

local notation "H₀" => (scalarLevel hμ hcf)
local notation "X₀" => Mark A H₀
local notation "Y₀" => Mark B H₀
local notation "K₀" => Profile.markedKernel ι Λ F.pairSection F.pairTransfer n
local notation "K₁" => Profile.markedKernel ι ℓ G.pairSection G.pairTransfer n
local notation "K₂" => Profile.markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n
local notation "D₀" => generator (Real.log n) b.order (LinearMap.toContinuousLinearMap (F.scalarStep.restrictScalars ℝ))
local notation "D₁" => generator (Real.log n) b.order (LinearMap.toContinuousLinearMap (G.scalarStep.restrictScalars ℝ))
variable (V : Local B P.menu.A)
local notation "J₁" => annulus radialCut (Profile.scalarKernel G V)
local notation "w₁" => Profile.legMark G V
local notation "π₁" => δ.projectTensor H₀

include hu hz hM hC hΛ hℓ

theorem arc_passage (hsep : ∀ u, δ.project u = 0 → δ.dot u = 0 → u = 0)
    (h₁ : Profile.WardFor (Real.log n) b.order G.scalarStep K₁)
    (h₂ : Profile.WardFor (Real.log n) b.order G.scalarStep K₂)
    :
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
  ∀ (Q : X₀ →L[ℝ] Y₀) (S : Y₀ →L[ℝ] Y₀),
    Flux D₁ J₁ S →
    (∀ u, π₁ (D₀ u) = D₁ (π₁ u)) →
    (∀ u, Q (D₀ u) = D₁ (Q u) + S (π₁ u)) →
    Rigidity.Ward.RegularKernel K₂ → Rigidity.Ward.TailKernel K₂ →
    D₁ w₁ = 0 →
    (∀ v (m : ℕ) (y : Grid (ι × Fin 3)), site n m y ∈ (separation ι).region →
      ∀ l : B →ₗ[ℝ] ℝ, Split radialCut (n:ℝ)⁻¹ π₁ Q J₁ K₁ K₂ w₁ (site n m y) v l
        (l (δ.dot (K₀ (site n m y) v)))) →
    (∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v i, Contact T radialCut (n:ℝ)⁻¹ D₁ S J₁ K₁ K₂ w₁ v i) →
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
  dsimp only
  intro Q S hS hp hQ hk ht hw hs hc
  have hz' := L.projected_origin b c δ.project z hz
  exact hS.row_ascent (A := D₀) (L := K₀) (G := K₁) (K := K₂)
    (p := π₁) (π := δ.projectOp) (δ := δ.dotOp) (Q := Q)
    C.ratio hp hQ (δ.separateEqual hsep)
    (L.arc_kernel_project hμ hcf hL hr hu b c δ z hz F G hM hC hΛ hℓ)
    (L.arc_joint hμ hcf hL hr b z hz F hΛ)
    h₁ (L.arc_joint hμ hcf hL hr c _ hz' G hℓ)
    h₂ (L.arc_joint hμ hcf hL hr c _ hz' G hℓ)
    hk ht hw hs hc

end UniqueCFT.Report.Radial.CubeChart
end
